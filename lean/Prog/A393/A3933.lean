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
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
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
import Seq.B000.C033
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A393301: a(1) = 0; for n > 1, a(n) is the smallest unused number k such that k! contains the concatenation of a(1), a(2), ..., a(n-1) as a substring.

The programs for A393301, there is no canonical definition to state claims against.
-/

/-! ## A393301.P2920081860106059695

`A336414(3*n)-A092673(A081156(2*n))`
-/

namespace A393301.P2920081860106059695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336414 (3 * n) - A092673 (A081156 (2 * n)).toNat

end

end A393301.P2920081860106059695

/-!
# A393302: Numerator of Sum_{k=1..floor((n+1)/2)} binomial(n, 2*k-2) * c(k), where c(k) = A002430(k)/A036279(k) is the k-th positive coefficient in the Taylor series for tan(x).

The programs for A393302, there is no canonical definition to state claims against.
-/

/-! ## A393302.P5689422731777210831

`A023590(A023603(a(n-1)))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=8`
-/

namespace A393302.P5689422731777210831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 5, 8] fun n a =>
  A023590 (A023603 (a (n - 1)).toNat).toNat

end

end A393302.P5689422731777210831

/-! ## A393302.P3485219089621530022

`A089440(A276955(a(n-1)))` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=5, a(5)=8`
-/

namespace A393302.P3485219089621530022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 5, 8] fun n a =>
  A089440 (A276955 (a (n - 1)).toNat).toNat

end

end A393302.P3485219089621530022

/-!
# A393303: Denominator of Sum_{k=1..floor((n+1)/2)} binomial(n, 2*k-2) * c(k), where c(k) = A002430(k)/A036279(k) is the k-th positive coefficient in the Taylor series for tan(x).

The programs for A393303, there is no canonical definition to state claims against.
-/

/-! ## A393303.P7733504249571594071

`A050350(A073090(n))`
-/

namespace A393303.P7733504249571594071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050350 (A073090 n).toNat

end

end A393303.P7733504249571594071

/-! ## A393303.P18073596739472951399

`A355567(∑[A211871(3*n)])`
-/

namespace A393303.P18073596739472951399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211871 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355567 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A393303.P18073596739472951399

/-! ## A393303.P8937797498237267894

`A390894(A053013(n+1)+A028242(n))`
-/

namespace A393303.P8937797498237267894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390894 (A053013 (n + 1) + A028242 n).toNat

end

end A393303.P8937797498237267894

/-! ## A393303.P18129222292052410321

`A049606(and(A251259(n+1), A302928(n+1)))`
-/

namespace A393303.P18129222292052410321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049606 (Int.land (A251259 (n + 1)) (A302928 (n + 1))).toNat

end

end A393303.P18129222292052410321

/-! ## A393303.P2976466856089215711

`A000265(record[A133910(n+1)*A133910(n+5)])`
-/

namespace A393303.P2976466856089215711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133910 (n + 1) * A133910 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A393303.P2976466856089215711

/-!
# A393307: Number computed by Wolfram's 2-state 2-symbol Turing machine 2977 when started with n on the tape.

The programs for A393307, the canonical program `A393307.P16840033001540489795` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393307 has offset 1).

The definition of A393307 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393307.P16840033001540489795

`and(n+1, (n+2)%4+n)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393307

/-- `and(n+1, (n+2)%4+n)` -/
def P16840033001540489795.Spec : Prop :=
  ∀ n, (P16840033001540489795.a n : ℤ) = A393307 (n + 1)

theorem P16840033001540489795.correct : P16840033001540489795.Spec := by
  intro n
  simp only [A393307, Nat.add_sub_cancel]

end A393307

/-! ## A393307.P11966358535951206790

`and(and(3, n+2)+n, n+1)`
-/

namespace A393307.P11966358535951206790
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (Nat.land 3 (n + 2) + n) (n + 1)

end

end A393307.P11966358535951206790

namespace A393307

/-- `and(and(3, n+2)+n, n+1)` -/
def P11966358535951206790.Spec : Prop :=
  ∀ n, (P11966358535951206790.a n : ℤ) = A393307 (n + 1)

end A393307

/-! ## A393307.P14469875928030982321

`xor(1, or(n+3, -(n+3)))+n+2`
-/

namespace A393307.P14469875928030982321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (Int.lor (n + 3 : ℤ) (-(n + 3 : ℤ))) + (n + 2 : ℤ)

end

end A393307.P14469875928030982321

namespace A393307

/-- `xor(1, or(n+3, -(n+3)))+n+2` -/
def P14469875928030982321.Spec : Prop :=
  ∀ n, P14469875928030982321.a n = A393307 (n + 1)

end A393307

/-! ## A393307.P6023091251032249634

`A129760(xor(1, n+1)+1)`
-/

namespace A393307.P6023091251032249634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129760 (Nat.xor 1 (n + 1) + 1)

end

end A393307.P6023091251032249634

namespace A393307

/-- `A129760(xor(1, n+1)+1)` -/
def P6023091251032249634.Spec : Prop :=
  ∀ n, P6023091251032249634.a n = A393307 (n + 1)

end A393307

/-! ## A393307.P7410797388503307846

`and(n+1, A165754(n+1))`
-/

namespace A393307.P7410797388503307846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A165754 (n + 1))

end

end A393307.P7410797388503307846

namespace A393307

/-- `and(n+1, A165754(n+1))` -/
def P7410797388503307846.Spec : Prop :=
  ∀ n, P7410797388503307846.a n = A393307 (n + 1)

end A393307

/-! ## A393307.P13389450713296597320

`and(n+1, A168232(n+2))`
-/

namespace A393307.P13389450713296597320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A168232 (n + 2))

end

end A393307.P13389450713296597320

namespace A393307

/-- `and(n+1, A168232(n+2))` -/
def P13389450713296597320.Spec : Prop :=
  ∀ n, P13389450713296597320.a n = A393307 (n + 1)

end A393307

/-! ## A393307.P7092279161972799649

`A104594(A124356(n+1))`
-/

namespace A393307.P7092279161972799649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104594 (A124356 (n + 1)).toNat

end

end A393307.P7092279161972799649

namespace A393307

/-- `A104594(A124356(n+1))` -/
def P7092279161972799649.Spec : Prop :=
  ∀ n, P7092279161972799649.a n = A393307 (n + 1)

end A393307

/-! ## A393307.P14426704514038895566

`and(n+1, A204991(n+3))`
-/

namespace A393307.P14426704514038895566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n + 1 : ℤ) (A204991 (n + 3))

end

end A393307.P14426704514038895566

namespace A393307

/-- `and(n+1, A204991(n+3))` -/
def P14426704514038895566.Spec : Prop :=
  ∀ n, P14426704514038895566.a n = A393307 (n + 1)

end A393307

/-!
# A393308: Halting time for Wolfram's 2-state 2-symbol Turing machine 2977 when started with n on the tape.

The programs for A393308, there is no canonical definition to state claims against.
-/

/-! ## A393308.P14355752444379083749

`A239931(Δ[A000695(n+2)])`
-/

namespace A393308.P14355752444379083749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000695 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239931 (f1 (n + 1) - f1 n).toNat

end

end A393308.P14355752444379083749

/-! ## A393308.P11793631190774422308

`A393211(A087230(n+1))+A053381(A194455(n+1))`
-/

namespace A393308.P11793631190774422308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393211 (A087230 (n + 1)).toNat + A053381 (A194455 (n + 1)).toNat

end

end A393308.P11793631190774422308

/-! ## A393308.P7457399246445100349

`A335182(3*n+5)^A051064(A001006(n))`
-/

namespace A393308.P7457399246445100349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A335182 (3 * n + 5) : ℚ) ^ (A051064 (A001006 n).toNat : ℤ)

end

end A393308.P7457399246445100349

/-! ## A393308.P1219606190871147089

`A393211(A087230(n+1))+A085785(A282961(n+1))`
-/

namespace A393308.P1219606190871147089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393211 (A087230 (n + 1)).toNat + A085785 (A282961 (n + 1)).toNat

end

end A393308.P1219606190871147089

/-!
# A393309: a(n) = floor(n! / prime(n)).

The programs for A393309, the canonical program `A393309.P12315744972852364962` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393309 has offset 1).

The definition of A393309 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)!/A000040(n+1))` (program `A393309.P12315744972852364962`, by `A393309.P12315744972852364962.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393309.P12315744972852364962

`floor((n+1)!/A000040(n+1))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A393309

/-- `floor((n+1)!/A000040(n+1))` -/
def P12315744972852364962.Spec : Prop :=
  ∀ n, P12315744972852364962.a n = A393309 (n + 1)

theorem P12315744972852364962.correct : P12315744972852364962.Spec := by
  intro n
  simp only [A393309, Nat.add_sub_cancel]

end A393309

/-! ## A393309.P2810685636653889346

`floor(A000142(n)/Δ[A007504(n)]*(n+1))`
-/

namespace A393309.P2810685636653889346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 n : ℚ) / (f1 (n + 1) - f1 n : ℚ) * (n + 1 : ℚ)⌋

end

end A393309.P2810685636653889346

namespace A393309

/-- `floor(A000142(n)/Δ[A007504(n)]*(n+1))` -/
def P2810685636653889346.Spec : Prop :=
  ∀ n, P2810685636653889346.a n = A393309 (n + 1)

end A393309

/-! ## A393309.P4678618521459518976

`floor(A000142(n)/record[A162753(n)]*(n+1))`
-/

namespace A393309.P4678618521459518976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162753 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 n : ℚ) / (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) * (n + 1 : ℚ)⌋

end

end A393309.P4678618521459518976

namespace A393309

/-- `floor(A000142(n)/record[A162753(n)]*(n+1))` -/
def P4678618521459518976.Spec : Prop :=
  ∀ n, P4678618521459518976.a n = A393309 (n + 1)

end A393309

/-! ## A393309.P11988956906347638731

`floor(A000142(n)/(A014692(n+1)+n)*(n+1))`
-/

namespace A393309.P11988956906347638731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 n : ℚ) / (A014692 (n + 1) + (n : ℤ) : ℚ) * (n + 1 : ℚ)⌋

end

end A393309.P11988956906347638731

namespace A393309

/-- `floor(A000142(n)/(A014692(n+1)+n)*(n+1))` -/
def P11988956906347638731.Spec : Prop :=
  ∀ n, P11988956906347638731.a n = A393309 (n + 1)

end A393309

/-! ## A393309.P11780359407307685226

`floor(A000142(n+1)/A000040(n+1))`
-/

namespace A393309.P11780359407307685226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)⌋

end

end A393309.P11780359407307685226

namespace A393309

/-- `floor(A000142(n+1)/A000040(n+1))` -/
def P11780359407307685226.Spec : Prop :=
  ∀ n, P11780359407307685226.a n = A393309 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11780359407307685226.correct : P11780359407307685226.Spec := by
  intro n
  simp only [A393309, Nat.add_sub_cancel, A393309.P11780359407307685226.a, A393309.P12315744972852364962.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000142, A000142.P3272619076580183195.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393309

/-! ## A393309.P10569615201828002890

`floor(A033312(n+1)/A000040(n+1))`
-/

namespace A393309.P10569615201828002890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A033312 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)⌋

end

end A393309.P10569615201828002890

namespace A393309

/-- `floor(A033312(n+1)/A000040(n+1))` -/
def P10569615201828002890.Spec : Prop :=
  ∀ n, P10569615201828002890.a n = A393309 (n + 1)

end A393309

/-! ## A393309.P1346808589969030722

`floor(A000142(n+1)/A008578(n+2))`
-/

namespace A393309.P1346808589969030722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000142 (n + 1) : ℚ) / (A008578 (n + 2) : ℚ)⌋

end

end A393309.P1346808589969030722

namespace A393309

/-- `floor(A000142(n+1)/A008578(n+2))` -/
def P1346808589969030722.Spec : Prop :=
  ∀ n, P1346808589969030722.a n = A393309 (n + 1)

end A393309

/-! ## A393309.P13945955964357588714

`(A000142(n+1)-A091858(n+1))/A000040(n+1)`
-/

namespace A393309.P13945955964357588714
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) - A091858 (n + 1) : ℚ) / (A000040 (n + 1) : ℚ)

end

end A393309.P13945955964357588714

namespace A393309

/-- `(A000142(n+1)-A091858(n+1))/A000040(n+1)` -/
def P13945955964357588714.Spec : Prop :=
  ∀ n, P13945955964357588714.a n = (A393309 (n + 1) : ℚ)

end A393309

/-!
# A393312: Triangle read by rows: T(n,k) = (n-k-1)! * binomial(n,k) if n+k is odd, else 0.

The programs for A393312, there is no canonical definition to state claims against.
-/

/-! ## A393312.P17240338216010600883

`lcm(A162590(n), A238385(n))`
-/

namespace A393312.P17240338216010600883
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A162590 n) (A238385 n)

end

end A393312.P17240338216010600883

/-!
# A393313: G.f. A(x) satisfies: A(x) = (1 + x + x^2)^2 * A(x^3) / (1 - x).

The programs for A393313, the canonical program `A393313.P9944757430971594284` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393313 has offset 0).

The definition of A393313 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2188 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393313.P9944757430971594284

`∑[a(n-1)+a(floor(n/3))]` with `a(0)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393313

/-- `∑[a(n-1)+a(floor(n/3))]` -/
def P9944757430971594284.Spec : Prop :=
  ∀ n, (P9944757430971594284.a n : ℤ) = A393313 n

theorem P9944757430971594284.correct : P9944757430971594284.Spec := by
  intro n
  simp only [A393313]

end A393313

/-! ## A393313.P16665659754273327624

`∑[A005704(n)]`
-/

namespace A393313.P16665659754273327624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005704 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393313.P16665659754273327624

namespace A393313

/-- `∑[A005704(n)]` -/
def P16665659754273327624.Spec : Prop :=
  ∀ n, P16665659754273327624.a n = A393313 n

/-- Found by the tactic `unfold_references`. -/
theorem P16665659754273327624.correct : P16665659754273327624.Spec := by
  intro n
  simp only [A393313, Nat.add_sub_cancel, A393313.P16665659754273327624.f1, A393313.P16665659754273327624.a, A393313.P9944757430971594284.f1, A393313.P9944757430971594284.a, A005704, A005704.P7204327875039928643.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393313

/-! ## A393313.P6432910184553628005

`∑[∑[A062051(n)]]`
-/

namespace A393313.P6432910184553628005
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062051 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393313.P6432910184553628005

namespace A393313

/-- `∑[∑[A062051(n)]]` -/
def P6432910184553628005.Spec : Prop :=
  ∀ n, P6432910184553628005.a n = A393313 n

end A393313

/-! ## A393313.P14047443527955597954

`A005704(3*n+2)/3`
-/

namespace A393313.P14047443527955597954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005704 (3 * n + 2) : ℚ) / 3

end

end A393313.P14047443527955597954

namespace A393313

/-- `A005704(3*n+2)/3` -/
def P14047443527955597954.Spec : Prop :=
  ∀ n, P14047443527955597954.a n = (A393313 n : ℚ)

end A393313

/-! ## A393313.P8728706166260148906

`A062051(3*n)+a(n-1)` with `a(0)=1`
-/

namespace A393313.P8728706166260148906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A062051 (3 * n) + a (n - 1)

end

end A393313.P8728706166260148906

namespace A393313

/-- `A062051(3*n)+a(n-1)` -/
def P8728706166260148906.Spec : Prop :=
  ∀ n, P8728706166260148906.a n = A393313 n

end A393313

/-! ## A393313.P14196942328494600352

`∑[∑[A306727(A024401(n+1))]]`
-/

namespace A393313.P14196942328494600352
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306727 (A024401 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393313.P14196942328494600352

namespace A393313

/-- `∑[∑[A306727(A024401(n+1))]]` -/
def P14196942328494600352.Spec : Prop :=
  ∀ n, P14196942328494600352.a n = A393313 n

end A393313

/-!
# A393314: G.f. A(x) satisfies: A(x) = (1 + x + x^2 + x^3)^2 * A(x^4) / (1 - x).

The programs for A393314, the canonical program `A393314.P6534115869234177053` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393314 has offset 0).

The definition of A393314 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393314.P6534115869234177053

`∑[a(n-1)+a(floor(n/4))]` with `a(0)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393314

/-- `∑[a(n-1)+a(floor(n/4))]` -/
def P6534115869234177053.Spec : Prop :=
  ∀ n, (P6534115869234177053.a n : ℤ) = A393314 n

theorem P6534115869234177053.correct : P6534115869234177053.Spec := by
  intro n
  simp only [A393314]

end A393314

/-! ## A393314.P9644737717603818599

`∑[A005705(n)]`
-/

namespace A393314.P9644737717603818599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005705 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393314.P9644737717603818599

namespace A393314

/-- `∑[A005705(n)]` -/
def P9644737717603818599.Spec : Prop :=
  ∀ n, P9644737717603818599.a n = A393314 n

/-- Found by the tactic `unfold_references`. -/
theorem P9644737717603818599.correct : P9644737717603818599.Spec := by
  intro n
  simp only [A393314, Nat.add_sub_cancel, A393314.P9644737717603818599.f1, A393314.P9644737717603818599.a, A393314.P6534115869234177053.f1, A393314.P6534115869234177053.a, A005705, A005705.P9520510629403342121.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393314

/-! ## A393314.P14098985006661462198

`A005705(A004767(n))/4`
-/

namespace A393314.P14098985006661462198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005705 (A004767 n).toNat : ℚ) / 4

end

end A393314.P14098985006661462198

namespace A393314

/-- `A005705(A004767(n))/4` -/
def P14098985006661462198.Spec : Prop :=
  ∀ n, P14098985006661462198.a n = (A393314 n : ℚ)

end A393314

/-! ## A393314.P5090147109049928805

`∑[A292477(∑[3+n])]`
-/

namespace A393314.P5090147109049928805
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292477 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393314.P5090147109049928805

namespace A393314

/-- `∑[A292477(∑[3+n])]` -/
def P5090147109049928805.Spec : Prop :=
  ∀ n, P5090147109049928805.a n = A393314 n

end A393314

/-! ## A393314.P2523153033609713320

`∑[A089688(A133263(n+3)+1)]`
-/

namespace A393314.P2523153033609713320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089688 (A133263 (n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393314.P2523153033609713320

namespace A393314

/-- `∑[A089688(A133263(n+3)+1)]` -/
def P2523153033609713320.Spec : Prop :=
  ∀ n, P2523153033609713320.a n = A393314 n

end A393314

/-! ## A393314.P11058253123485732245

`∑[A089688((n+3)²-A055998(n))]`
-/

namespace A393314.P11058253123485732245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089688 (((n + 3) ^ 2 : ℤ) - A055998 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393314.P11058253123485732245

namespace A393314

/-- `∑[A089688((n+3)²-A055998(n))]` -/
def P11058253123485732245.Spec : Prop :=
  ∀ n, P11058253123485732245.a n = A393314 n

end A393314

/-!
# A393315: G.f. A(x) satisfies: A(x) = A(x^3) / (1 - x - x^2).

The programs for A393315, there is no canonical definition to state claims against.
-/

/-! ## A393315.P4213773113025668789

`A218557(A218556(n+1))-1`
-/

namespace A393315.P4213773113025668789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218557 (A218556 (n + 1)).toNat - 1

end

end A393315.P4213773113025668789

/-! ## A393315.P4297193097036036284

`A137814(n)-A107348(A000217(n))`
-/

namespace A393315.P4297193097036036284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137814 n - A107348 (A000217 n).toNat

end

end A393315.P4297193097036036284

/-! ## A393315.P4526597519484606184

`A218557(n)-A113370(A000217(n))`
-/

namespace A393315.P4526597519484606184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218557 n - A113370 (A000217 n).toNat

end

end A393315.P4526597519484606184

/-! ## A393315.P9735607421211460746

`A351018(n)+A285495(A241349(2*n+5))`
-/

namespace A393315.P9735607421211460746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351018 n + A285495 (A241349 (2 * n + 5)).toNat

end

end A393315.P9735607421211460746

/-! ## A393315.P9198494519970328808

`A096491(A022916(n))`
-/

namespace A393315.P9198494519970328808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096491 (A022916 n).toNat

end

end A393315.P9198494519970328808

/-!
# A393316: G.f. A(x) satisfies: A(x) = A(x^3) / (1 - x - x^2 - x^3).

The programs for A393316, there is no canonical definition to state claims against.
-/

/-! ## A393316.P5406409133780092972

`A374681(n)+A339890(A080635(n))`
-/

namespace A393316.P5406409133780092972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374681 n + A339890 (A080635 n).toNat

end

end A393316.P5406409133780092972

/-! ## A393316.P7530450748735735678

`A179010(A175826(n+3))+A001383(n+1)`
-/

namespace A393316.P7530450748735735678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179010 (A175826 (n + 3)).toNat + A001383 (n + 1)

end

end A393316.P7530450748735735678

/-!
# A393317: Maximum halting time for any of the 4096 Wolfram 2-state 2-symbol Turing machines across all n-bit inputs.

The programs for A393317, there is no canonical definition to state claims against.
-/

/-! ## A393317.P5836548459096461553

`A390627(A108529(n+1)+A014192(n+5))`
-/

namespace A393317.P5836548459096461553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390627 (A108529 (n + 1) + A014192 (n + 5)).toNat

end

end A393317.P5836548459096461553

/-!
# A393321: Triangle read by rows: T(n,k) is the number of graceful Prüfer codes on n vertices whose first element equals k (0 <= k <= n-1).

The programs for A393321, there is no canonical definition to state claims against.
-/

/-! ## A393321.P6452022256185159407

`A352517(A266770(2*(n+2)))*A352522(n)`
-/

namespace A393321.P6452022256185159407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352517 (A266770 (2 * (n + 2))).toNat * A352522 n

end

end A393321.P6452022256185159407

/-! ## A393321.P15463187700850550534

`A178798(A343011(3*n+5))+A138066(2*n+5)`
-/

namespace A393321.P15463187700850550534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178798 (A343011 (3 * n + 5)).toNat + A138066 (2 * n + 5)

end

end A393321.P15463187700850550534

/-!
# A393324: Smallest prime p such that omega(q^2 - p^2) = n where q is the next prime after p.

The programs for A393324, there is no canonical definition to state claims against.
-/

/-! ## A393324.P13331593311817040242

`A285983(A360229(n+1))`
-/

namespace A393324.P13331593311817040242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285983 (A360229 (n + 1)).toNat

end

end A393324.P13331593311817040242

/-!
# A393326: Number of connected induced subgraphs in the n-necklace graph.

The programs for A393326, the canonical program `A393326.P11322102043773576211` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393326 has offset 0).

The definition of A393326 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393326.P10204178871689597994

`ogf((1+7x+25x^2-75x^3)/(1-8x+22x^2-24x^3+9x^4))`
-/

namespace A393326.P10204178871689597994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 25, -75] [1, -8, 22, -24, 9] n

end

end A393326.P10204178871689597994

namespace A393326

/-- `ogf((1+7x+25x^2-75x^3)/(1-8x+22x^2-24x^3+9x^4))` -/
def P10204178871689597994.Spec : Prop :=
  ∀ n, P10204178871689597994.a n = A393326 n

/-- Found by the tactic `generating_function`. -/
theorem P10204178871689597994.correct : P10204178871689597994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393326, Nat.add_sub_cancel, A393326.P10204178871689597994.a, A393326.P11322102043773576211.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393326

/-! ## A393326.P9522084100231336200

`((15*n+2)*3^n-21*n)/2`
-/

namespace A393326.P9522084100231336200
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((15 * n + 2) * 3 ^ n : ℤ) - (21 * n : ℤ) : ℚ) / 2

end

end A393326.P9522084100231336200

namespace A393326

/-- `((15*n+2)*3^n-21*n)/2` -/
def P9522084100231336200.Spec : Prop :=
  ∀ n, P9522084100231336200.a n = (A393326 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9522084100231336200.correct : P9522084100231336200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A393326, Nat.add_sub_cancel, A393326.P9522084100231336200.a, A393326.P11322102043773576211.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A393326, Nat.add_sub_cancel, A393326.P9522084100231336200.a, A393326.P11322102043773576211.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A393326

/-! ## A393326.P11322102043773576211

`8*a(n-1)-22*a(n-2)+24*a(n-3)-9*a(n-4)` with `a(0)=1, a(1)=15, a(2)=123, a(3)=603`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393326

/-- `8*a(n-1)-22*a(n-2)+24*a(n-3)-9*a(n-4)` -/
def P11322102043773576211.Spec : Prop :=
  ∀ n, P11322102043773576211.a n = A393326 n

theorem P11322102043773576211.correct : P11322102043773576211.Spec := by
  intro n
  simp only [A393326]

end A393326

/-!
# A393327: a(n) = (1/2)*n*(n+3)*(n+4).

The programs for A393327, the canonical program `A393327.P2666079404015355865` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393327 has offset 0).

The definition of A393327 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/2*n*(n+3)*(n+4)` (program `A393327.P1726746816851771471`, by `A393327.P1726746816851771471.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393327.P5109368672254106083

`n*(n+3)*(n+4)/2`
-/

namespace A393327.P5109368672254106083
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 3) * (n + 4) : ℚ) / 2

end

end A393327.P5109368672254106083

namespace A393327

/-- `n*(n+3)*(n+4)/2` -/
def P5109368672254106083.Spec : Prop :=
  ∀ n, P5109368672254106083.a n = (A393327 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5109368672254106083.correct : P5109368672254106083.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A393327, Nat.add_sub_cancel, A393327.P5109368672254106083.a, A393327.P2666079404015355865.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A393327, Nat.add_sub_cancel, A393327.P5109368672254106083.a, A393327.P2666079404015355865.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A393327

/-! ## A393327.P5497145124217440824

`ogf((10x-10x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A393327.P5497145124217440824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, -10, 3] [1, -4, 6, -4, 1] n

end

end A393327.P5497145124217440824

namespace A393327

/-- `ogf((10x-10x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P5497145124217440824.Spec : Prop :=
  ∀ n, P5497145124217440824.a n = A393327 n

/-- Found by the tactic `generating_function`. -/
theorem P5497145124217440824.correct : P5497145124217440824.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393327, Nat.add_sub_cancel, A393327.P5497145124217440824.a, A393327.P2666079404015355865.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393327

/-! ## A393327.P1726746816851771471

`1/2*n*(n+3)*(n+4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393327.P1726746816851771471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (n : ℚ) * (n + 3 : ℚ) * (n + 4 : ℚ)

end

end A393327.P1726746816851771471

namespace A393327

/-- `1/2*n*(n+3)*(n+4)` -/
def P1726746816851771471.Spec : Prop :=
  ∀ n, P1726746816851771471.a n = (A393327 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1726746816851771471.correct : P1726746816851771471.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A393327, Nat.add_sub_cancel, A393327.P1726746816851771471.a, A393327.P2666079404015355865.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A393327, Nat.add_sub_cancel, A393327.P1726746816851771471.a, A393327.P2666079404015355865.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A393327

/-! ## A393327.P2666079404015355865

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=10, a(2)=30, a(3)=63`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393327

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P2666079404015355865.Spec : Prop :=
  ∀ n, P2666079404015355865.a n = A393327 n

theorem P2666079404015355865.correct : P2666079404015355865.Spec := by
  intro n
  simp only [A393327]

end A393327

/-! ## A393327.P13520072763827944391

`C(4+n, 2)*n`
-/

namespace A393327.P13520072763827944391
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 + n) 2 * n

end

end A393327.P13520072763827944391

namespace A393327

/-- `C(4+n, 2)*n` -/
def P13520072763827944391.Spec : Prop :=
  ∀ n, (P13520072763827944391.a n : ℤ) = A393327 n

end A393327

/-! ## A393327.P3815788165101356335

`record[(n-4)*C(n, 2)]`
-/

namespace A393327.P3815788165101356335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 4) * (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393327.P3815788165101356335

namespace A393327

/-- `record[(n-4)*C(n, 2)]` -/
def P3815788165101356335.Spec : Prop :=
  ∀ n, P3815788165101356335.a n = A393327 n

end A393327

/-! ## A393327.P4140577073072424533

`lcm(n, n/Δ[2/(n+3)])`
-/

namespace A393327.P4140577073072424533
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (n + 3 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (SequenceMachineLib.roundAway ((n : ℚ) / (f1 (n + 1) - f1 n)))

end

end A393327.P4140577073072424533

namespace A393327

/-- `lcm(n, n/Δ[2/(n+3)])` -/
def P4140577073072424533.Spec : Prop :=
  ∀ n, (P4140577073072424533.a n : ℤ) = A393327 n

end A393327

/-! ## A393327.P13700455396932348668

`∑[∑[a(n-1)+3]]` with `a(0)=0, a(1)=10, a(2)=10`
-/

namespace A393327.P13700455396932348668
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 10, 10] fun n f2 =>
  f2 (n - 1) + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393327.P13700455396932348668

namespace A393327

/-- `∑[∑[a(n-1)+3]]` -/
def P13700455396932348668.Spec : Prop :=
  ∀ n, (P13700455396932348668.a n : ℤ) = A393327 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13700455396932348668.correct : P13700455396932348668.Spec := by
  sequence_tactic Tactics.keepers_merged [A393327] [A393327.P13700455396932348668.f2, A393327.P13700455396932348668.f1, A393327.P13700455396932348668.a, A393327.P2666079404015355865.a] []

end A393327

/-! ## A393327.P14830991565686579384

`Δ[C(∑[n+2], 2)]-(n+3)²`
-/

namespace A393327.P14830991565686579384
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - ((n + 3) ^ 2 : ℤ)

end

end A393327.P14830991565686579384

namespace A393327

/-- `Δ[C(∑[n+2], 2)]-(n+3)²` -/
def P14830991565686579384.Spec : Prop :=
  ∀ n, P14830991565686579384.a n = A393327 n

end A393327

/-! ## A393327.P71741437905908153

`A162260(n+1)-2+n`
-/

namespace A393327.P71741437905908153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162260 (n + 1) - 2 + (n : ℤ)

end

end A393327.P71741437905908153

namespace A393327

/-- `A162260(n+1)-2+n` -/
def P71741437905908153.Spec : Prop :=
  ∀ n, P71741437905908153.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P71741437905908153.correct : P71741437905908153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P71741437905908153.a, A393327.P2666079404015355865.a] [A162260, A162260.P728240139045869496.a]

end A393327

/-! ## A393327.P18212998233287787609

`A111694(n+1)+2*n`
-/

namespace A393327.P18212998233287787609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111694 (n + 1) + (2 * n : ℤ)

end

end A393327.P18212998233287787609

namespace A393327

/-- `A111694(n+1)+2*n` -/
def P18212998233287787609.Spec : Prop :=
  ∀ n, P18212998233287787609.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18212998233287787609.correct : P18212998233287787609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P18212998233287787609.a, A393327.P2666079404015355865.a] [A111694, A111694.P10360190150979546833.a, A034856, A034856.P1676305901281367657.a]

end A393327

/-! ## A393327.P16314282032451141781

`A033537(n)+A027480(n)`
-/

namespace A393327.P16314282032451141781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033537 n + A027480 n

end

end A393327.P16314282032451141781

namespace A393327

/-- `A033537(n)+A027480(n)` -/
def P16314282032451141781.Spec : Prop :=
  ∀ n, P16314282032451141781.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16314282032451141781.correct : P16314282032451141781.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P16314282032451141781.a, A393327.P2666079404015355865.a] [A027480, A027480.P4665495128858654812.a, A033537, A033537.P12257875096179782365.a]

end A393327

/-! ## A393327.P16662498535156123439

`A067725(n)+A002411(n)`
-/

namespace A393327.P16662498535156123439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067725 n + A002411 n

end

end A393327.P16662498535156123439

namespace A393327

/-- `A067725(n)+A002411(n)` -/
def P16662498535156123439.Spec : Prop :=
  ∀ n, P16662498535156123439.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16662498535156123439.correct : P16662498535156123439.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P16662498535156123439.a, A393327.P2666079404015355865.a] [A002411, A002411.P3000284336972342338.a, A067725, A067725.P18258344800788486266.a]

end A393327

/-! ## A393327.P6771217794301641631

`A135705(n)+A060354(n)`
-/

namespace A393327.P6771217794301641631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135705 n + A060354 n

end

end A393327.P6771217794301641631

namespace A393327

/-- `A135705(n)+A060354(n)` -/
def P6771217794301641631.Spec : Prop :=
  ∀ n, P6771217794301641631.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6771217794301641631.correct : P6771217794301641631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P6771217794301641631.a, A393327.P2666079404015355865.a] [A060354, A060354.P5541652509067826457.a, A135705, A135705.P9136998948891428335.a]

end A393327

/-! ## A393327.P9176777195939040396

`A279895(n)+A006002(n)`
-/

namespace A393327.P9176777195939040396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279895 n + A006002 n

end

end A393327.P9176777195939040396

namespace A393327

/-- `A279895(n)+A006002(n)` -/
def P9176777195939040396.Spec : Prop :=
  ∀ n, P9176777195939040396.a n = A393327 n

end A393327

/-! ## A393327.P12100516580340343130

`A267370(n)+A055999(n)`
-/

namespace A393327.P12100516580340343130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267370 n + A055999 n

end

end A393327.P12100516580340343130

namespace A393327

/-- `A267370(n)+A055999(n)` -/
def P12100516580340343130.Spec : Prop :=
  ∀ n, P12100516580340343130.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12100516580340343130.correct : P12100516580340343130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P12100516580340343130.a, A393327.P2666079404015355865.a] [A055999, A055999.P16398122736794671467.a, A267370, A267370.P17383826425187002967.a, A002411, A002411.P3000284336972342338.a, A028895, A028895.P13551597639118349483.a]

end A393327

/-! ## A393327.P898698580254581726

`A005587(n)-A327032(n)`
-/

namespace A393327.P898698580254581726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005587 n - A327032 n

end

end A393327.P898698580254581726

namespace A393327

/-- `A005587(n)-A327032(n)` -/
def P898698580254581726.Spec : Prop :=
  ∀ n, P898698580254581726.a n = A393327 n

end A393327

/-! ## A393327.P8142116475786315551

`A047732(n)+A034857(n+1)`
-/

namespace A393327.P8142116475786315551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047732 n + A034857 (n + 1)

end

end A393327.P8142116475786315551

namespace A393327

/-- `A047732(n)+A034857(n+1)` -/
def P8142116475786315551.Spec : Prop :=
  ∀ n, P8142116475786315551.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8142116475786315551.correct : P8142116475786315551.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P8142116475786315551.a, A393327.P2666079404015355865.a] [A034857, A034857.P3747301016411614854.a, A047732, A047732.P11496206871586496479.a]

end A393327

/-! ## A393327.P16588629154952632680

`A127736(n+1)+A014209(n)`
-/

namespace A393327.P16588629154952632680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127736 (n + 1) + A014209 n

end

end A393327.P16588629154952632680

namespace A393327

/-- `A127736(n+1)+A014209(n)` -/
def P16588629154952632680.Spec : Prop :=
  ∀ n, P16588629154952632680.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16588629154952632680.correct : P16588629154952632680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P16588629154952632680.a, A393327.P2666079404015355865.a] [A014209, A014209.P8391054817103649375.a, A127736, A127736.P1544195889050059924.a]

end A393327

/-! ## A393327.P1772328081962252560

`A162260(n+1)+A023444(n)`
-/

namespace A393327.P1772328081962252560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162260 (n + 1) + A023444 n

end

end A393327.P1772328081962252560

namespace A393327

/-- `A162260(n+1)+A023444(n)` -/
def P1772328081962252560.Spec : Prop :=
  ∀ n, P1772328081962252560.a n = A393327 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1772328081962252560.correct : P1772328081962252560.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393327] [A393327.P1772328081962252560.a, A393327.P2666079404015355865.a] [A023444, A023444.P8712163668128210297.a, A162260, A162260.P728240139045869496.a]

end A393327

/-!
# A393328: Number of total dominating sets in the n-necklace graph.

The programs for A393328, the canonical program `A393328.P534508410916098894` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393328 has offset 0).

The definition of A393328 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393328.P534508410916098894

`ogf((4-33x+2x^2-21x^3)/(1-11x+x^2-21x^3-6x^4))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393328

/-- `ogf((4-33x+2x^2-21x^3)/(1-11x+x^2-21x^3-6x^4))` -/
def P534508410916098894.Spec : Prop :=
  ∀ n, P534508410916098894.a n = A393328 n

theorem P534508410916098894.correct : P534508410916098894.Spec := by
  intro n
  simp only [A393328]

end A393328

/-!
# A393329: Self-convolution of the sequence b(n) = A004187(n) = F(4*n)/3, where F(n) are Fibonacci numbers.

The programs for A393329, the canonical program `A393329.P16063588259219489897` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393329 has offset 0).

The definition of A393329 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393329.P8543904995983654853

`ogf(x^2/(1-14x+51x^2-14x^3+x^4))`
-/

namespace A393329.P8543904995983654853
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -14, 51, -14, 1] n

end

end A393329.P8543904995983654853

namespace A393329

/-- `ogf(x^2/(1-14x+51x^2-14x^3+x^4))` -/
def P8543904995983654853.Spec : Prop :=
  ∀ n, P8543904995983654853.a n = A393329 n

/-- Found by the tactic `generating_function`. -/
theorem P8543904995983654853.correct : P8543904995983654853.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393329, Nat.add_sub_cancel, A393329.P8543904995983654853.a, A393329.P16063588259219489897.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393329

/-! ## A393329.P16063588259219489897

`14*a(n-1)-51*a(n-2)+14*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=14`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393329

/-- `14*a(n-1)-51*a(n-2)+14*a(n-3)-a(n-4)` -/
def P16063588259219489897.Spec : Prop :=
  ∀ n, P16063588259219489897.a n = A393329 n

theorem P16063588259219489897.correct : P16063588259219489897.Spec := by
  intro n
  simp only [A393329]

end A393329

/-! ## A393329.P1614427556946193153

`(7*(n-1)*a(n-1)-n*a(n-2))/(n-2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A393329.P1614427556946193153
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ((7 * ((n : ℤ) - 1) : ℚ) * a (n - 1) - (n : ℚ) * a (n - 2)) / ((n : ℤ) - 2 : ℚ)

end

end A393329.P1614427556946193153

namespace A393329

/-- `(7*(n-1)*a(n-1)-n*a(n-2))/(n-2)` -/
def P1614427556946193153.Spec : Prop :=
  ∀ n, P1614427556946193153.a n = (A393329 n : ℚ)

end A393329

/-! ## A393329.P8927867249300219086

`∑{#}[n, A004187(#)*A004187(n-#)]`
-/

namespace A393329.P8927867249300219086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A004187 k * A004187 (n - k)

end

end A393329.P8927867249300219086

namespace A393329

/-- `∑{#}[n, A004187(#)*A004187(n-#)]` -/
def P8927867249300219086.Spec : Prop :=
  ∀ n, P8927867249300219086.a n = A393329 n

end A393329

/-!
# A393330: a(n) is the smallest k for which A391684(k) = n.

The programs for A393330, there is no canonical definition to state claims against.
-/

/-! ## A393330.P4695417635512884270

`∏{p}[A364281(A326847(n+1)), #]`
-/

namespace A393330.P4695417635512884270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364281 (A326847 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A393330.P4695417635512884270

/-!
# A393332: Nonnegative integers k such that the Manhattan distance between the vector of proportions of the digits 0-9 in 2^k and the uniform distribution (1/10, ..., 1/10) sets a new minimum.

The programs for A393332, there is no canonical definition to state claims against.
-/

/-! ## A393332.P7871758971364421473

`∩[A023777(n+1), A393331(n+1)]`
-/

namespace A393332.P7871758971364421473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023777 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393331 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A393332.P7871758971364421473

/-! ## A393332.P1343658329383375279

`or(A035199(A237133(2*(n+2))), A393331(n+1))`
-/

namespace A393332.P1343658329383375279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035199 (A237133 (2 * (n + 2))).toNat) (A393331 (n + 1))

end

end A393332.P1343658329383375279

/-!
# A393336: a(n) is the sum of positions of 1's minus sum of positions of 0's in the binary expansion of n.

The programs for A393336, the canonical program `A393336.P13809973050334025134` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393336 has offset 0).

The definition of A393336 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A029931, A359400, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A393336.P13809973050334025134

`A029931(n)-A359400(n)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A393336

/-- `A029931(n)-A359400(n)` -/
def P13809973050334025134.Spec : Prop :=
  ∀ n, P13809973050334025134.a n = A393336 n

theorem P13809973050334025134.correct : P13809973050334025134.Spec := by
  intro n
  simp only [A393336]

end A393336

/-! ## A393336.P5116582926205770852

`A029931(n)-A029931(A035327(n))`
-/

namespace A393336.P5116582926205770852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029931 n - A029931 (A035327 n).toNat

end

end A393336.P5116582926205770852

namespace A393336

/-- `A029931(n)-A029931(A035327(n))` -/
def P5116582926205770852.Spec : Prop :=
  ∀ n, P5116582926205770852.a n = A393336 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5116582926205770852.correct : P5116582926205770852.Spec := by
  sequence_tactic Tactics.offset_window_closers [A393336] [A393336.P5116582926205770852.a, A393336.P13809973050334025134.a] []

end A393336

/-! ## A393336.P3378677641151109236

`2*A029931(n)-A070939(n)*(A070939(n)+1)/2`
-/

namespace A393336.P3378677641151109236
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A029931 n : ℚ) - (A070939 n * (A070939 n + 1) : ℚ) / 2

end

end A393336.P3378677641151109236

namespace A393336

/-- `2*A029931(n)-A070939(n)*(A070939(n)+1)/2` -/
def P3378677641151109236.Spec : Prop :=
  ∀ n, P3378677641151109236.a n = (A393336 n : ℚ)

end A393336

/-! ## A393336.P4013180832570549008

`log2(A029930(n))-A359400(n)`
-/

namespace A393336.P4013180832570549008
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A029930 n : ℝ) - (A359400 n : ℝ)

end

end A393336.P4013180832570549008

namespace A393336

/-- `log2(A029930(n))-A359400(n)` -/
def P4013180832570549008.Spec : Prop :=
  ∀ n, P4013180832570549008.a n = (A393336 n : ℝ)

end A393336

/-! ## A393336.P15107803495186991801

`A073642(n)+A000120(n)-A359400(n)`
-/

namespace A393336.P15107803495186991801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 n + A000120 n - A359400 n

end

end A393336.P15107803495186991801

namespace A393336

/-- `A073642(n)+A000120(n)-A359400(n)` -/
def P15107803495186991801.Spec : Prop :=
  ∀ n, P15107803495186991801.a n = A393336 n

end A393336

/-! ## A393336.P9491868876735450852

`A283981(n)+A280700(n)-A359400(n)`
-/

namespace A393336.P9491868876735450852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283981 n + A280700 n - A359400 n

end

end A393336.P9491868876735450852

namespace A393336

/-- `A283981(n)+A280700(n)-A359400(n)` -/
def P9491868876735450852.Spec : Prop :=
  ∀ n, P9491868876735450852.a n = A393336 n

/-- Found by the tactic `unfold_references`. -/
theorem P9491868876735450852.correct : P9491868876735450852.Spec := by
  intro n
  simp only [A393336, Nat.add_sub_cancel, A393336.P9491868876735450852.a, A393336.P13809973050334025134.a, A029931, A029931.P9873769426762813119.a, A280700, A280700.P14793683405892301722.a, A283981, A283981.P14600652629483997425.a, A359400, A359400.P8597808526579173198.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, A029930, A029930.P11577499233529821410.a, A035327, A035327.P258997810375859489.a, A053644, A053644.P1707366427427647095.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A393336

/-! ## A393336.P15225573637127716921

`A124757(n)+A029837(n+1)-A359400(n)`
-/

namespace A393336.P15225573637127716921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124757 n + A029837 (n + 1) - A359400 n

end

end A393336.P15225573637127716921

namespace A393336

/-- `A124757(n)+A029837(n+1)-A359400(n)` -/
def P15225573637127716921.Spec : Prop :=
  ∀ n, P15225573637127716921.a n = A393336 n

end A393336

/-! ## A393336.P3168767842393024751

`A197354(n)-A073642(n)-A359400(n)`
-/

namespace A393336.P3168767842393024751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197354 n - A073642 n - A359400 n

end

end A393336.P3168767842393024751

namespace A393336

/-- `A197354(n)-A073642(n)-A359400(n)` -/
def P3168767842393024751.Spec : Prop :=
  ∀ n, P3168767842393024751.a n = A393336 n

end A393336

/-! ## A393336.P6814831896006644780

`A000120(n)*A070939(n)-A231204(n)-A359400(n)`
-/

namespace A393336.P6814831896006644780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 n * A070939 n - A231204 n - A359400 n

end

end A393336.P6814831896006644780

namespace A393336

/-- `A000120(n)*A070939(n)-A231204(n)-A359400(n)` -/
def P6814831896006644780.Spec : Prop :=
  ∀ n, P6814831896006644780.a n = A393336 n

end A393336

/-! ## A393336.P16366543417741195692

`A231204(n)-A359495(2*n)-A359400(n)`
-/

namespace A393336.P16366543417741195692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231204 n - A359495 (2 * n) - A359400 n

end

end A393336.P16366543417741195692

namespace A393336

/-- `A231204(n)-A359495(2*n)-A359400(n)` -/
def P16366543417741195692.Spec : Prop :=
  ∀ n, P16366543417741195692.a n = A393336 n

end A393336

/-! ## A393336.P8784920477944527463

`A073642(2*n)-A359400(n)`
-/

namespace A393336.P8784920477944527463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073642 (2 * n) - A359400 n

end

end A393336.P8784920477944527463

namespace A393336

/-- `A073642(2*n)-A359400(n)` -/
def P8784920477944527463.Spec : Prop :=
  ∀ n, P8784920477944527463.a n = A393336 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8784920477944527463.correct : P8784920477944527463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393336] [A393336.P8784920477944527463.a, A393336.P13809973050334025134.a] [A029931, A029931.P9873769426762813119.a, A073642, A073642.P15123079599203656975.a, A359400, A359400.P8597808526579173198.a, A029930, A029930.P11577499233529821410.a, A035327, A035327.P258997810375859489.a, A053644, A053644.P1707366427427647095.a]

end A393336

/-! ## A393336.P18238195585056549731

`A231204(A145341(n+1))-A359400(n)`
-/

namespace A393336.P18238195585056549731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231204 (A145341 (n + 1)).toNat - A359400 n

end

end A393336.P18238195585056549731

namespace A393336

/-- `A231204(A145341(n+1))-A359400(n)` -/
def P18238195585056549731.Spec : Prop :=
  ∀ n, P18238195585056549731.a n = A393336 n

end A393336

/-!
# A393337: Number of connected unlabeled graphs with composition number n.

The programs for A393337, there is no canonical definition to state claims against.
-/

/-! ## A393337.P4945350569970256252

`val(A334299(A132975(n+1)), A334299(2*(n+1)))`
-/

namespace A393337.P4945350569970256252
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A334299 (A132975 (n + 1)).toNat).toNat (A334299 (2 * (n + 1))).toNat

end

end A393337.P4945350569970256252

/-! ## A393337.P6630621319654657179

`A221886(3*n+2)%(A008480(n+3)+1)`
-/

namespace A393337.P6630621319654657179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A221886 (3 * n + 2)) (A008480 (n + 3) + 1)

end

end A393337.P6630621319654657179

/-! ## A393337.P15510482712992469145

`and(A069290(n+1), A080577(A011782(n)))`
-/

namespace A393337.P15510482712992469145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A069290 (n + 1)) (A080577 (A011782 n).toNat)

end

end A393337.P15510482712992469145

/-! ## A393337.P18041871007462047971

`A249223(A243055(n+1)+A161804(n+3))`
-/

namespace A393337.P18041871007462047971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249223 (A243055 (n + 1) + A161804 (n + 3)).toNat

end

end A393337.P18041871007462047971

/-! ## A393337.P2888849240966158324

`A345197(∑[A060819(n+1)]+1)`
-/

namespace A393337.P2888849240966158324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060819 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345197 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A393337.P2888849240966158324

/-!
# A393338: Records in A393337.

The programs for A393338, there is no canonical definition to state claims against.
-/

/-! ## A393338.P9068896353280739573

`record[A393337(n+1)]`
-/

namespace A393338.P9068896353280739573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393337 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393338.P9068896353280739573

/-! ## A393338.P15516443623520716695

`A393337(A393339(1+n))`
-/

namespace A393338.P15516443623520716695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393337 (A393339 (1 + n)).toNat

end

end A393338.P15516443623520716695

/-! ## A393338.P11905120555692161804

`xor(A032982(n+1), A099331(n))`
-/

namespace A393338.P11905120555692161804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A032982 (n + 1)) (A099331 n)

end

end A393338.P11905120555692161804

/-! ## A393338.P1490526833768249529

`record[A373451(n)+A037902(2*n)]`
-/

namespace A393338.P1490526833768249529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373451 n + A037902 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393338.P1490526833768249529

/-!
# A393339: Indices of records in A393337.

The programs for A393339, there is no canonical definition to state claims against.
-/

/-! ## A393339.P13330854030471107719

`record[A072994(4*(n+4)+n-1)]`
-/

namespace A393339.P13330854030471107719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072994 ((4 * (n + 4) : ℤ) + ((n : ℤ) - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393339.P13330854030471107719

/-! ## A393339.P17652375379977387256

`A025612(A299540(n))`
-/

namespace A393339.P17652375379977387256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025612 (A299540 n).toNat

end

end A393339.P17652375379977387256

/-! ## A393339.P5379238832053666846

`A067945(A298871(n))`
-/

namespace A393339.P5379238832053666846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067945 (A298871 n).toNat

end

end A393339.P5379238832053666846

/-! ## A393339.P12849360091170966803

`A303981(A182195(n))`
-/

namespace A393339.P12849360091170966803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303981 (A182195 n).toNat

end

end A393339.P12849360091170966803

/-! ## A393339.P16714038597230388740

`A003592(A019470(n+1))`
-/

namespace A393339.P16714038597230388740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003592 (A019470 (n + 1)).toNat

end

end A393339.P16714038597230388740

/-!
# A393341: Number of Cayley permutations of size n avoiding 123 and 321.

The programs for A393341, the canonical program `A393341.P5942685347156901658` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393341 has offset 0).

The definition of A393341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393341.P5942685347156901658

`ogf((1-4x+7x^2-2x^3+4x^4)/(1-5x+9x^2-7x^3+2x^4))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393341

/-- `ogf((1-4x+7x^2-2x^3+4x^4)/(1-5x+9x^2-7x^3+2x^4))` -/
def P5942685347156901658.Spec : Prop :=
  ∀ n, P5942685347156901658.a n = A393341 n

theorem P5942685347156901658.correct : P5942685347156901658.Spec := by
  intro n
  simp only [A393341]

end A393341

/-! ## A393341.P5278711190021740170

`A332639(3*n+4)+A329314(A117633(n))`
-/

namespace A393341.P5278711190021740170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332639 (3 * n + 4) + A329314 (A117633 n).toNat

end

end A393341.P5278711190021740170

namespace A393341

/-- `A332639(3*n+4)+A329314(A117633(n))` -/
def P5278711190021740170.Spec : Prop :=
  ∀ n, P5278711190021740170.a n = A393341 n

end A393341

/-!
# A393342: a(n) is the smallest prime number p, such that the sequence of n consecutive prime numbers modulo n starting with p is a palindromic.

The programs for A393342, there is no canonical definition to state claims against.
-/

/-! ## A393342.P13129709383178919737

`A149780(a(n-1))` with `a(0)=2, a(1)=3, a(2)=2`
-/

namespace A393342.P13129709383178919737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 2] fun n a =>
  A149780 (a (n - 1)).toNat

end

end A393342.P13129709383178919737

/-!
# A393343: Number of Cayley permutations of size n avoiding 132 and 213.

The programs for A393343, the canonical program `A393343.P5115787409294094998` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393343 has offset 0).

The definition of A393343 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393343.P7916197087737154379

`ogf((1-5x+8x^2-6x^3+x^4)/(1-6x+11x^2-10x^3+2x^4))`
-/

namespace A393343.P7916197087737154379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 8, -6, 1] [1, -6, 11, -10, 2] n

end

end A393343.P7916197087737154379

namespace A393343

/-- `ogf((1-5x+8x^2-6x^3+x^4)/(1-6x+11x^2-10x^3+2x^4))` -/
def P7916197087737154379.Spec : Prop :=
  ∀ n, P7916197087737154379.a n = A393343 n

/-- Found by the tactic `generating_function`. -/
theorem P7916197087737154379.correct : P7916197087737154379.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393343, Nat.add_sub_cancel, A393343.P7916197087737154379.a, A393343.P5115787409294094998.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A393343

/-! ## A393343.P5115787409294094998

`6*a(n-1)-11*a(n-2)+10*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=11, a(4)=42`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393343

/-- `6*a(n-1)-11*a(n-2)+10*a(n-3)-2*a(n-4)` -/
def P5115787409294094998.Spec : Prop :=
  ∀ n, P5115787409294094998.a n = A393343 n

theorem P5115787409294094998.correct : P5115787409294094998.Spec := by
  intro n
  simp only [A393343]

end A393343

/-! ## A393343.P7487529247563489910

`A154449(A030228(n)+A001835(n))`
-/

namespace A393343.P7487529247563489910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154449 (A030228 n + A001835 n).toNat

end

end A393343.P7487529247563489910

namespace A393343

/-- `A154449(A030228(n)+A001835(n))` -/
def P7487529247563489910.Spec : Prop :=
  ∀ n, P7487529247563489910.a n = A393343 n

end A393343

/-!
# A393344: Number of Cayley permutations of size n avoiding 123 and 231.

The programs for A393344, the canonical program `A393344.P18184537299585354477` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393344 has offset 0).

The definition of A393344 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393344.P18184537299585354477

`ogf((1-10x+41x^2-86x^3+96x^4-56x^5+12x^6)/(1-11x+49x^2-113x^3+142x^4-92x^5+24x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393344

/-- `ogf((1-10x+41x^2-86x^3+96x^4-56x^5+12x^6)/(1-11x+49x^2-113x^3+142x^4-92x^5+24x^6))` -/
def P18184537299585354477.Spec : Prop :=
  ∀ n, P18184537299585354477.a n = A393344 n

theorem P18184537299585354477.correct : P18184537299585354477.Spec := by
  intro n
  simp only [A393344]

end A393344

/-! ## A393344.P11048296069608657460

`A255045(∑[a(n-1)/(1-3/4)])` with `a(0)=1, a(1)=7`
-/

namespace A393344.P11048296069608657460
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 7] fun n f1 =>
  f1 (n - 1) / (1 - (3 : ℚ) / 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255045 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A393344.P11048296069608657460

namespace A393344

/-- `A255045(∑[a(n-1)/(1-3/4)])` -/
def P11048296069608657460.Spec : Prop :=
  ∀ n, P11048296069608657460.a n = A393344 n

end A393344

/-! ## A393344.P2777771101637382229

`A376958(∑[A294799(n)]-1)`
-/

namespace A393344.P2777771101637382229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294799 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376958 (∑ j ∈ Finset.range (n + 1), f1 j - 1).toNat

end

end A393344.P2777771101637382229

namespace A393344

/-- `A376958(∑[A294799(n)]-1)` -/
def P2777771101637382229.Spec : Prop :=
  ∀ n, P2777771101637382229.a n = A393344 n

end A393344

/-!
# A393346: Lower (1,1/3) midsequence of (n^2) and (n^3); see Comments.

The programs for A393346, the canonical program `A393346.P13900380405011831716` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393346 has offset 0).

The definition of A393346 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393346.P9236759584573439565

`floor(n²*(3+n)/3)`
-/

namespace A393346.P9236759584573439565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n ^ 2 * (3 + n) : ℚ) / 3⌋

end

end A393346.P9236759584573439565

namespace A393346

/-- `floor(n²*(3+n)/3)` -/
def P9236759584573439565.Spec : Prop :=
  ∀ n, P9236759584573439565.a n = A393346 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P9236759584573439565.correct : P9236759584573439565.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393346, Nat.add_sub_cancel, A393346.P9236759584573439565.a, A393346.P13900380405011831716.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl⟩ : ∃ k, m = 3 * k ∨ m = 3 * k + 1 ∨ m = 3 * k + 2 := ⟨m / 3, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A393346

/-! ## A393346.P13900380405011831716

`ogf((x+3x^2+3x^3-x^4)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393346

/-- `ogf((x+3x^2+3x^3-x^4)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))` -/
def P13900380405011831716.Spec : Prop :=
  ∀ n, P13900380405011831716.a n = A393346 n

theorem P13900380405011831716.correct : P13900380405011831716.Spec := by
  intro n
  simp only [A393346]

end A393346

/-! ## A393346.P10649127807227025045

`record[floor((n-3)²*n/3)]`
-/

namespace A393346.P10649127807227025045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n : ℤ) - 3) ^ 2 * (n : ℤ) : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393346.P10649127807227025045

namespace A393346

/-- `record[floor((n-3)²*n/3)]` -/
def P10649127807227025045.Spec : Prop :=
  ∀ n, P10649127807227025045.a n = A393346 n

end A393346

/-! ## A393346.P18353386019336325833

`∑[∑[2*n]-n²%3]`
-/

namespace A393346.P18353386019336325833
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ((n ^ 2 % 3 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393346.P18353386019336325833

namespace A393346

/-- `∑[∑[2*n]-n²%3]` -/
def P18353386019336325833.Spec : Prop :=
  ∀ n, P18353386019336325833.a n = A393346 n

/-- Found by the tactic `generating_function`. -/
theorem P18353386019336325833.correct : P18353386019336325833.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393346, Nat.add_sub_cancel, A393346.P18353386019336325833.f2, A393346.P18353386019336325833.f1, A393346.P18353386019336325833.a, A393346.P13900380405011831716.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393346

/-! ## A393346.P1433534138587348909

`∑[∑[6+a(n-3)]]` with `a(0)=0, a(1)=1, a(2)=4, a(3)=7`
-/

namespace A393346.P1433534138587348909
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4, 7] fun n f2 =>
  6 + f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393346.P1433534138587348909

namespace A393346

/-- `∑[∑[6+a(n-3)]]` -/
def P1433534138587348909.Spec : Prop :=
  ∀ n, (P1433534138587348909.a n : ℤ) = A393346 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1433534138587348909.correct : P1433534138587348909.Spec := by
  sequence_tactic Tactics.keepers_merged [A393346] [A393346.P1433534138587348909.f2, A393346.P1433534138587348909.f1, A393346.P1433534138587348909.a, A393346.P13900380405011831716.a] []

end A393346

/-! ## A393346.P7503866921166227085

`∑[∑[∑[floor(a(n-3))]]]` with `a(0)=0, a(1)=1, a(2)=3, a(3)=3, a(4)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A393346.P7503866921166227085
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 3, 3, 0] fun n f3 =>
  f3 (n - 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393346.P7503866921166227085

namespace A393346

/-- `∑[∑[∑[floor(a(n-3))]]]` -/
def P7503866921166227085.Spec : Prop :=
  ∀ n, (P7503866921166227085.a n : ℤ) = A393346 n

end A393346

/-! ## A393346.P1079106177879566068

`A131476(n)+n²`
-/

namespace A393346.P1079106177879566068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131476 n + (n ^ 2 : ℤ)

end

end A393346.P1079106177879566068

namespace A393346

/-- `A131476(n)+n²` -/
def P1079106177879566068.Spec : Prop :=
  ∀ n, P1079106177879566068.a n = A393346 n

end A393346

/-! ## A393346.P11755117193000214628

`A171452(n)+∑[n²]`
-/

namespace A393346.P11755117193000214628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171452 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A393346.P11755117193000214628

namespace A393346

/-- `A171452(n)+∑[n²]` -/
def P11755117193000214628.Spec : Prop :=
  ∀ n, P11755117193000214628.a n = A393346 n

end A393346

/-! ## A393346.P12991437638939436956

`A131477(n+1)-(n+1)`
-/

namespace A393346.P12991437638939436956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131477 (n + 1) - (n + 1 : ℤ)

end

end A393346.P12991437638939436956

namespace A393346

/-- `A131477(n+1)-(n+1)` -/
def P12991437638939436956.Spec : Prop :=
  ∀ n, P12991437638939436956.a n = A393346 n

end A393346

/-! ## A393346.P5812779320739455870

`A084990(n)+A002264(n)`
-/

namespace A393346.P5812779320739455870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084990 n + A002264 n

end

end A393346.P5812779320739455870

namespace A393346

/-- `A084990(n)+A002264(n)` -/
def P5812779320739455870.Spec : Prop :=
  ∀ n, P5812779320739455870.a n = A393346 n

end A393346

/-! ## A393346.P6748268157859362842

`A264938(n)+A007290(n)`
-/

namespace A393346.P6748268157859362842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264938 n + A007290 n

end

end A393346.P6748268157859362842

namespace A393346

/-- `A264938(n)+A007290(n)` -/
def P6748268157859362842.Spec : Prop :=
  ∀ n, P6748268157859362842.a n = A393346 n

end A393346

/-! ## A393346.P12937484819148258058

`A005900(n)-A152728(n)`
-/

namespace A393346.P12937484819148258058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n - A152728 n

end

end A393346.P12937484819148258058

namespace A393346

/-- `A005900(n)-A152728(n)` -/
def P12937484819148258058.Spec : Prop :=
  ∀ n, P12937484819148258058.a n = A393346 n

end A393346

/-! ## A393346.P11315090572000019449

`A268684(n)-A002901(n)`
-/

namespace A393346.P11315090572000019449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268684 n - A002901 n

end

end A393346.P11315090572000019449

namespace A393346

/-- `A268684(n)-A002901(n)` -/
def P11315090572000019449.Spec : Prop :=
  ∀ n, P11315090572000019449.a n = A393346 n

end A393346

/-! ## A393346.P154689710505668130

`A393347(n)-A011655(n)`
-/

namespace A393346.P154689710505668130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393347 n - A011655 n

end

end A393346.P154689710505668130

namespace A393346

/-- `A393347(n)-A011655(n)` -/
def P154689710505668130.Spec : Prop :=
  ∀ n, P154689710505668130.a n = A393346 n

end A393346

/-! ## A393346.P1298187335522923288

`A101986(n)-A389143(n)`
-/

namespace A393346.P1298187335522923288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101986 n - A389143 n

end

end A393346.P1298187335522923288

namespace A393346

/-- `A101986(n)-A389143(n)` -/
def P1298187335522923288.Spec : Prop :=
  ∀ n, P1298187335522923288.a n = A393346 n

end A393346

/-! ## A393346.P3388185723859945719

`A145069(n)-A047212(n+1)`
-/

namespace A393346.P3388185723859945719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145069 n - A047212 (n + 1)

end

end A393346.P3388185723859945719

namespace A393346

/-- `A145069(n)-A047212(n+1)` -/
def P3388185723859945719.Spec : Prop :=
  ∀ n, P3388185723859945719.a n = A393346 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P3388185723859945719.correct : P3388185723859945719.Spec := by
  sequence_tactic Tactics.window7_closers_references [A393346] [A393346.P3388185723859945719.a, A393346.P13900380405011831716.a] [A047212, A047212.P2417433116165128359.a, A145069, A145069.P205354830491156560.a]

end A393346

/-! ## A393346.P12972938700275486926

`A212973(n)-A143975(n+1)`
-/

namespace A393346.P12972938700275486926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212973 n - A143975 (n + 1)

end

end A393346.P12972938700275486926

namespace A393346

/-- `A212973(n)-A143975(n+1)` -/
def P12972938700275486926.Spec : Prop :=
  ∀ n, P12972938700275486926.a n = A393346 n

end A393346

/-! ## A393346.P12398989845644290746

`∑[(n+1)²-A117571(n+1)]`
-/

namespace A393346.P12398989845644290746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A117571 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393346.P12398989845644290746

namespace A393346

/-- `∑[(n+1)²-A117571(n+1)]` -/
def P12398989845644290746.Spec : Prop :=
  ∀ n, P12398989845644290746.a n = A393346 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12398989845644290746.correct : P12398989845644290746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393346, Nat.add_sub_cancel, A393346.P12398989845644290746.f1, A393346.P12398989845644290746.a, A393346.P13900380405011831716.a, A117571, A117571.P8155775988359818362.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, 3, 3, -1] [1, -3, 3, -2, 3, -3, 1] [1] [1, -3, 3, -2, 3, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, 2] [1, -1, 0, -1, 1] [1, -1] [1, -2, 1, -1, 2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A393346

/-!
# A393347: Upper (1,1/3) midsequence of (n^2) and (n^3); see Comments.

The programs for A393347, the canonical program `A393347.P8817937632762201135` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393347 has offset 0).

The definition of A393347 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393347.P8817937632762201135

`ogf((2x+x^2+3x^3+x^4-x^5)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393347

/-- `ogf((2x+x^2+3x^3+x^4-x^5)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))` -/
def P8817937632762201135.Spec : Prop :=
  ∀ n, P8817937632762201135.a n = A393347 n

theorem P8817937632762201135.correct : P8817937632762201135.Spec := by
  intro n
  simp only [A393347]

end A393347

/-! ## A393347.P15814452499056685244

`ceil((1+n/3)*n²)`
-/

namespace A393347.P15814452499056685244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(1 + (n : ℚ) / 3) * (n ^ 2 : ℚ)⌉

end

end A393347.P15814452499056685244

namespace A393347

/-- `ceil((1+n/3)*n²)` -/
def P15814452499056685244.Spec : Prop :=
  ∀ n, P15814452499056685244.a n = A393347 n

end A393347

/-! ## A393347.P2270916161449242271

`∑[∑[2*n]+∑[n]%3]-n`
-/

namespace A393347.P2270916161449242271
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + (∑ j ∈ Finset.range (n + 1), f3 j) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A393347.P2270916161449242271

namespace A393347

/-- `∑[∑[2*n]+∑[n]%3]-n` -/
def P2270916161449242271.Spec : Prop :=
  ∀ n, P2270916161449242271.a n = A393347 n

/-- Found by the tactic `generating_function`. -/
theorem P2270916161449242271.correct : P2270916161449242271.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393347, Nat.add_sub_cancel, A393347.P2270916161449242271.f2, A393347.P2270916161449242271.f3, A393347.P2270916161449242271.f1, A393347.P2270916161449242271.a, A393347.P8817937632762201135.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A393347

/-! ## A393347.P1118424810615430478

`A213396(n)-n`
-/

namespace A393347.P1118424810615430478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213396 n - (n : ℤ)

end

end A393347.P1118424810615430478

namespace A393347

/-- `A213396(n)-n` -/
def P1118424810615430478.Spec : Prop :=
  ∀ n, P1118424810615430478.a n = A393347 n

end A393347

/-! ## A393347.P10254819107109655821

`A131477(n)+n²`
-/

namespace A393347.P10254819107109655821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131477 n + (n ^ 2 : ℤ)

end

end A393347.P10254819107109655821

namespace A393347

/-- `A131477(n)+n²` -/
def P10254819107109655821.Spec : Prop :=
  ∀ n, P10254819107109655821.a n = A393347 n

end A393347

/-! ## A393347.P13887447864558163343

`3*A060999(n)-n`
-/

namespace A393347.P13887447864558163343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A060999 n - (n : ℤ)

end

end A393347.P13887447864558163343

namespace A393347

/-- `3*A060999(n)-n` -/
def P13887447864558163343.Spec : Prop :=
  ∀ n, P13887447864558163343.a n = A393347 n

end A393347

/-! ## A393347.P14208610670830197242

`A393346(n)+A011655(n)`
-/

namespace A393347.P14208610670830197242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393346 n + A011655 n

end

end A393347.P14208610670830197242

namespace A393347

/-- `A393346(n)+A011655(n)` -/
def P14208610670830197242.Spec : Prop :=
  ∀ n, P14208610670830197242.a n = A393347 n

end A393347

/-! ## A393347.P219453559398912728

`A101986(n)-A389142(n)`
-/

namespace A393347.P219453559398912728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101986 n - A389142 n

end

end A393347.P219453559398912728

namespace A393347

/-- `A101986(n)-A389142(n)` -/
def P219453559398912728.Spec : Prop :=
  ∀ n, P219453559398912728.a n = A393347 n

end A393347

/-! ## A393347.P15146174166157017848

`A145069(n)-A047220(n+1)`
-/

namespace A393347.P15146174166157017848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145069 n - A047220 (n + 1)

end

end A393347.P15146174166157017848

namespace A393347

/-- `A145069(n)-A047220(n+1)` -/
def P15146174166157017848.Spec : Prop :=
  ∀ n, P15146174166157017848.a n = A393347 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P15146174166157017848.correct : P15146174166157017848.Spec := by
  sequence_tactic Tactics.window7_closers_references [A393347] [A393347.P15146174166157017848.a, A393347.P8817937632762201135.a] [A047220, A047220.P4379332822883347461.a, A145069, A145069.P205354830491156560.a]

end A393347

/-! ## A393347.P18053962889528513130

`A167875(n)-A032793(n+1)`
-/

namespace A393347.P18053962889528513130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167875 n - A032793 (n + 1)

end

end A393347.P18053962889528513130

namespace A393347

/-- `A167875(n)-A032793(n+1)` -/
def P18053962889528513130.Spec : Prop :=
  ∀ n, P18053962889528513130.a n = A393347 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18053962889528513130.correct : P18053962889528513130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A393347] [A393347.P18053962889528513130.a, A393347.P8817937632762201135.a] [A032793, A032793.P4527093573716052088.a, A167875, A167875.P13889355568165713195.a]

end A393347

/-!
# A393348: Number of edge cuts in the n-necklace graph.

The programs for A393348, the canonical program `A393348.P7676419597316792850` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393348 has offset 1).

The definition of A393348 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393348.P7676419597316792850

`64^(n+1)-(24*(n+1)+14)*14^n`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393348

/-- `64^(n+1)-(24*(n+1)+14)*14^n` -/
def P7676419597316792850.Spec : Prop :=
  ∀ n, P7676419597316792850.a n = A393348 (n + 1)

theorem P7676419597316792850.correct : P7676419597316792850.Spec := by
  intro n
  simp only [A393348, Nat.add_sub_cancel]

end A393348

/-!
# A393349: Number of irredundant sets in the n-necklace graph.

The programs for A393349, the canonical program `A393349.P14250571841811969332` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393349 has offset 0).

The definition of A393349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393349.P14250571841811969332

`ogf((6-25x-28x^2-51x^3-8x^4)/(1-5x-7x^2-17x^3-4x^4+8x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393349

/-- `ogf((6-25x-28x^2-51x^3-8x^4)/(1-5x-7x^2-17x^3-4x^4+8x^6))` -/
def P14250571841811969332.Spec : Prop :=
  ∀ n, P14250571841811969332.a n = A393349 n

theorem P14250571841811969332.correct : P14250571841811969332.Spec := by
  intro n
  simp only [A393349]

end A393349

/-!
# A393350: a(n) is the number of primes between A005101(n) and A005101(n + 1).

The programs for A393350, the canonical program `A393350.P6082447358434037089` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393350 has offset 1).

The definition of A393350 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A393350.P6082447358434037089

`Δ[A000720(A005101(1+n))]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A393350

/-- `Δ[A000720(A005101(1+n))]` -/
def P6082447358434037089.Spec : Prop :=
  ∀ n, P6082447358434037089.a n = A393350 (n + 1)

theorem P6082447358434037089.correct : P6082447358434037089.Spec := by
  intro n
  simp only [A393350, Nat.add_sub_cancel]

end A393350

/-! ## A393350.P2029690358255730872

`Δ[A000720(lt[A033879(n+1), 0])]`
-/

namespace A393350.P2029690358255730872
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393350.P2029690358255730872

namespace A393350

/-- `Δ[A000720(lt[A033879(n+1), 0])]` -/
def P2029690358255730872.Spec : Prop :=
  ∀ n, P2029690358255730872.a n = A393350 (n + 1)

end A393350

/-! ## A393350.P13869752066860118928

`Δ[A033270(A005101(n+1))]`
-/

namespace A393350.P13869752066860118928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A005101 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393350.P13869752066860118928

namespace A393350

/-- `Δ[A033270(A005101(n+1))]` -/
def P13869752066860118928.Spec : Prop :=
  ∀ n, P13869752066860118928.a n = A393350 (n + 1)

end A393350

/-! ## A393350.P15057219739222032078

`A228085(A035188(n+1)*A334953(3*n+5))`
-/

namespace A393350.P15057219739222032078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228085 (A035188 (n + 1) * A334953 (3 * n + 5)).toNat

end

end A393350.P15057219739222032078

namespace A393350

/-- `A228085(A035188(n+1)*A334953(3*n+5))` -/
def P15057219739222032078.Spec : Prop :=
  ∀ n, P15057219739222032078.a n = A393350 (n + 1)

end A393350

/-! ## A393350.P14216198341056105463

`Δ[A056811(A005101(n+1)²)]`
-/

namespace A393350.P14216198341056105463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056811 (A005101 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393350.P14216198341056105463

namespace A393350

/-- `Δ[A056811(A005101(n+1)²)]` -/
def P14216198341056105463.Spec : Prop :=
  ∀ n, P14216198341056105463.a n = A393350 (n + 1)

end A393350

/-!
# A393352: Number of circular parking functions of length n avoiding the patterns 123 and 132.

The programs for A393352, the canonical program `A393352.P14271255893120476876` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393352 has offset 0).

The definition of A393352 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393352.P14271255893120476876

`∑{#}[n-1, 2^gcd(#+1, n)]/2-(n-1)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393352

/-- `∑{#}[n-1, 2^gcd(#+1, n)]/2-(n-1)` -/
def P14271255893120476876.Spec : Prop :=
  ∀ n, P14271255893120476876.a n = (A393352 n : ℚ)

end A393352

/-! ## A393352.P1666857997300030105

`A052823(n)*((n-2)/2+1)+1`
-/

namespace A393352.P1666857997300030105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052823 n : ℚ) * (((n : ℤ) - 2 : ℚ) / 2 + 1) + 1

end

end A393352.P1666857997300030105

namespace A393352

/-- `A052823(n)*((n-2)/2+1)+1` -/
def P1666857997300030105.Spec : Prop :=
  ∀ n, P1666857997300030105.a n = (A393352 n : ℚ)

end A393352

/-! ## A393352.P8780394120789535880

`∑{d}[n, (2^(n/#-1)-1)*A000010(#)]+1`
-/

namespace A393352.P8780394120789535880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), ((2 : ℝ) ^ ((n : ℚ) / (d : ℚ) - 1 : ℝ) - 1) * (A000010 d : ℝ) + 1

end

end A393352.P8780394120789535880

namespace A393352

/-- `∑{d}[n, (2^(n/#-1)-1)*A000010(#)]+1` -/
def P8780394120789535880.Spec : Prop :=
  ∀ n, P8780394120789535880.a n = (A393352 n : ℝ)

end A393352

/-! ## A393352.P18340008047549982157

`A053635(n)/2-(n-1)`
-/

namespace A393352.P18340008047549982157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053635 n : ℚ) / 2 - ((n : ℤ) - 1 : ℚ)

end

end A393352.P18340008047549982157

namespace A393352

/-- `A053635(n)/2-(n-1)` -/
def P18340008047549982157.Spec : Prop :=
  ∀ n, P18340008047549982157.a n = (A393352 n : ℚ)

end A393352

/-! ## A393352.P18278374555177056254

`n*A000031(n)/2-(n-1)`
-/

namespace A393352.P18278374555177056254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A000031 n : ℚ) / 2 - ((n : ℤ) - 1 : ℚ)

end

end A393352.P18278374555177056254

namespace A393352

/-- `n*A000031(n)/2-(n-1)` -/
def P18278374555177056254.Spec : Prop :=
  ∀ n, P18278374555177056254.a n = (A393352 n : ℚ)

end A393352

/-! ## A393352.P7284995809122635187

`n*A052823(n)/A040000(n)+1`
-/

namespace A393352.P7284995809122635187
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A052823 n : ℚ) / (A040000 n : ℚ) + 1

end

end A393352.P7284995809122635187

namespace A393352

/-- `n*A052823(n)/A040000(n)+1` -/
def P7284995809122635187.Spec : Prop :=
  ∀ n, P7284995809122635187.a n = (A393352 n : ℚ)

end A393352

/-!
# A393375: Number of partitions p of n such that 3 * (number of distinct parts of p) <= (minimal multiplicity of the parts of p).

The programs for A393375, there is no canonical definition to state claims against.
-/

/-! ## A393375.P16575995090435754339

`A353835(A001045(n)+A000038(n))`
-/

namespace A393375.P16575995090435754339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353835 (A001045 n + A000038 n).toNat

end

end A393375.P16575995090435754339

/-! ## A393375.P12226361099331048405

`Δ[∑{#}[A005581(n), floor((n-1)/(#+3))]]`
-/

namespace A393375.P12226361099331048405
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005581 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ⌊((n : ℤ) - 1 : ℚ) / (k + 3 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393375.P12226361099331048405

/-! ## A393375.P4372458234030727633

`Δ[∑{#}[A022264(n), floor((n-1)/(#+3))]]`
-/

namespace A393375.P4372458234030727633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022264 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ⌊((n : ℤ) - 1 : ℚ) / (k + 3 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393375.P4372458234030727633

/-! ## A393375.P7244061063965558206

`Δ[∑{#}[A007894(n+1), floor((n-1)/(#+3))]]`
-/

namespace A393375.P7244061063965558206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007894 (n + 1 + 10)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, ⌊((n : ℤ) - 1 : ℚ) / (k + 3 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A393375.P7244061063965558206

/-!
# A393376: Maximum space used by any of the 4096 Wolfram 2-state 2-symbol Turing machines when started with n on the tape.

The programs for A393376, there is no canonical definition to state claims against.
-/

/-! ## A393376.P7382091297077491328

`A033265(A391977(1+n))`
-/

namespace A393376.P7382091297077491328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033265 (A391977 (1 + n)).toNat

end

end A393376.P7382091297077491328

/-! ## A393376.P1330910410832359784

`A334201(A391977(n+1)+1)`
-/

namespace A393376.P1330910410832359784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334201 (A391977 (n + 1) + 1).toNat

end

end A393376.P1330910410832359784

/-! ## A393376.P1244022026195706704

`A000005(A391977(n+1)+1)-2`
-/

namespace A393376.P1244022026195706704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A391977 (n + 1) + 1).toNat - 2

end

end A393376.P1244022026195706704

/-! ## A393376.P2897310858470632289

`A000523(A391977(n+1))`
-/

namespace A393376.P2897310858470632289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000523 (A391977 (n + 1)).toNat

end

end A393376.P2897310858470632289

/-! ## A393376.P15442364056603159244

`A048105(A391977(n+1)+1)`
-/

namespace A393376.P15442364056603159244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048105 (A391977 (n + 1) + 1).toNat

end

end A393376.P15442364056603159244

/-!
# A393379: The records of min(d(k), d(k+1), d(k+2)), where d(k) is the number of divisors of k (A000005).

The programs for A393379, there is no canonical definition to state claims against.
-/

/-! ## A393379.P15554275882364322846

`lt[A297411(A073711(n)), A248057(n+1)]`
-/

namespace A393379.P15554275882364322846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297411 (A073711 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248057 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393379.P15554275882364322846

/-! ## A393379.P14124749255092213631

`lt[A231204(n), A049604(A351290(n+1))]`
-/

namespace A393379.P14124749255092213631
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231204 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049604 (A351290 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393379.P14124749255092213631

/-! ## A393379.P10677141770034707532

`record[A066800(A008816(n))]`
-/

namespace A393379.P10677141770034707532
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066800 (A008816 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A393379.P10677141770034707532

/-! ## A393379.P18277793799112536300

`lt[A358170(n)², A016754(n)]`
-/

namespace A393379.P18277793799112536300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358170 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393379.P18277793799112536300

/-! ## A393379.P7507431361477820943

`lt[A358170(n), A026147(n+1)]`
-/

namespace A393379.P7507431361477820943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358170 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026147 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393379.P7507431361477820943

/-!
# A393382: a(0) = 1; a(n) = 2 * a(n-1) + a(floor(n/3)).

The programs for A393382, the canonical program `A393382.P1849362086677719438` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393382 has offset 0).

The definition of A393382 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(floor(n/3))` (program `A393382.P1849362086677719438`, by `A393382.P1849362086677719438.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393382.P1849362086677719438

`2*a(n-1)+a(floor(n/3))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393382

/-- `2*a(n-1)+a(floor(n/3))` -/
def P1849362086677719438.Spec : Prop :=
  ∀ n, (P1849362086677719438.a n : ℤ) = A393382 n

theorem P1849362086677719438.correct : P1849362086677719438.Spec := by
  intro n
  simp only [A393382]

end A393382

/-! ## A393382.P410513056978784866

`a(n-1)+a(n-1)+a(floor(n/3))` with `a(0)=1`
-/

namespace A393382.P410513056978784866
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + a ⌊(n : ℚ) / 3⌋.toNat)

end

end A393382.P410513056978784866

namespace A393382

/-- `a(n-1)+a(n-1)+a(floor(n/3))` -/
def P410513056978784866.Spec : Prop :=
  ∀ n, (P410513056978784866.a n : ℤ) = A393382 n

/-- Found by the tactic `unfold_ring`. -/
theorem P410513056978784866.correct : P410513056978784866.Spec := by
  intro n
  simp only [A393382, Nat.add_sub_cancel, A393382.P410513056978784866.a, A393382.P1849362086677719438.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A393382

/-! ## A393382.P16432523373660001672

`∑[A398041(n)]`
-/

namespace A393382.P16432523373660001672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398041 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393382.P16432523373660001672

namespace A393382

/-- `∑[A398041(n)]` -/
def P16432523373660001672.Spec : Prop :=
  ∀ n, P16432523373660001672.a n = A393382 n

end A393382

/-! ## A393382.P17654510782084457417

`∑[A065361(A374626(n))]`
-/

namespace A393382.P17654510782084457417
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065361 (A374626 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393382.P17654510782084457417

namespace A393382

/-- `∑[A065361(A374626(n))]` -/
def P17654510782084457417.Spec : Prop :=
  ∀ n, P17654510782084457417.a n = A393382 n

end A393382

/-!
# A393384: a(0) = 1; a(n) = a(n-1) + 2 * a(floor(n/3)).

The programs for A393384, the canonical program `A393384.P9696780041643210683` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393384 has offset 0).

The definition of A393384 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*a(floor(n/3))` (program `A393384.P9696780041643210683`, by `A393384.P9696780041643210683.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A393384.P9696780041643210683

`a(n-1)+2*a(floor(n/3))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393384

/-- `a(n-1)+2*a(floor(n/3))` -/
def P9696780041643210683.Spec : Prop :=
  ∀ n, (P9696780041643210683.a n : ℤ) = A393384 n

theorem P9696780041643210683.correct : P9696780041643210683.Spec := by
  intro n
  simp only [A393384]

end A393384

/-! ## A393384.P4582053530358990105

`lcm(2, a(floor(n/3)))+a(n-1)` with `a(0)=1`
-/

namespace A393384.P4582053530358990105
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a ⌊(n : ℚ) / 3⌋.toNat) + a (n - 1)

end

end A393384.P4582053530358990105

namespace A393384

/-- `lcm(2, a(floor(n/3)))+a(n-1)` -/
def P4582053530358990105.Spec : Prop :=
  ∀ n, (P4582053530358990105.a n : ℤ) = A393384 n

end A393384

/-! ## A393384.P259381135634991121

`a(floor(n/3))*2+a(A023443(n))` with `a(0)=1`
-/

namespace A393384.P259381135634991121
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a ⌊(n : ℚ) / 3⌋.toNat * 2 + a (A023443 n).toNat

end

end A393384.P259381135634991121

namespace A393384

/-- `a(floor(n/3))*2+a(A023443(n))` -/
def P259381135634991121.Spec : Prop :=
  ∀ n, (P259381135634991121.a n : ℤ) = A393384 n

end A393384

/-! ## A393384.P14577090084468609950

`A130823(record[A252648(n)²])`
-/

namespace A393384.P14577090084468609950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A252648 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130823 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A393384.P14577090084468609950

namespace A393384

/-- `A130823(record[A252648(n)²])` -/
def P14577090084468609950.Spec : Prop :=
  ∀ n, P14577090084468609950.a n = A393384 n

end A393384

/-!
# A393385: Number of minimal edge covers in the n-necklace graph.

The programs for A393385, the canonical program `A393385.P2107325569529261320` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A393385 has offset 0).

The definition of A393385 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A393385.P3714067064513694766

`ogf((3-14x-10x^2)/(1-7x-10x^2-6x^3))`
-/

namespace A393385.P3714067064513694766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -14, -10] [1, -7, -10, -6] n

end

end A393385.P3714067064513694766

namespace A393385

/-- `ogf((3-14x-10x^2)/(1-7x-10x^2-6x^3))` -/
def P3714067064513694766.Spec : Prop :=
  ∀ n, P3714067064513694766.a n = A393385 n

/-- Found by the tactic `generating_function`. -/
theorem P3714067064513694766.correct : P3714067064513694766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A393385, Nat.add_sub_cancel, A393385.P3714067064513694766.a, A393385.P2107325569529261320.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A393385

/-! ## A393385.P2107325569529261320

`7*a(n-1)+10*a(n-2)+6*a(n-3)` with `a(0)=3, a(1)=7, a(2)=69`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A393385

/-- `7*a(n-1)+10*a(n-2)+6*a(n-3)` -/
def P2107325569529261320.Spec : Prop :=
  ∀ n, (P2107325569529261320.a n : ℤ) = A393385 n

theorem P2107325569529261320.correct : P2107325569529261320.Spec := by
  intro n
  simp only [A393385]

end A393385

/-!
# A393386: Prime numbers in A391972, in the order in which they occur.

The programs for A393386, there is no canonical definition to state claims against.
-/

/-! ## A393386.P1015753683180861767

`A391972(A393398(n+1))`
-/

namespace A393386.P1015753683180861767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (A393398 (n + 1)).toNat

end

end A393386.P1015753683180861767

/-! ## A393386.P12481289306043385736

`A391972(n+1+A087128(n+1))`
-/

namespace A393386.P12481289306043385736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 ((n + 1 : ℤ) + A087128 (n + 1)).toNat

end

end A393386.P12481289306043385736

/-! ## A393386.P3469676245746194039

`p?[A391972(n+1)]`
-/

namespace A393386.P3469676245746194039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A393386.P3469676245746194039

/-! ## A393386.P13486944344088978508

`filter[A391972(n+1), A010051(#)]`
-/

namespace A393386.P13486944344088978508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A393386.P13486944344088978508

/-!
# A393388: Least prime factor of A254859.

The programs for A393388, there is no canonical definition to state claims against.
-/

/-! ## A393388.P8693142826772016854

`A020639(A254859(n+1))`
-/

namespace A393388.P8693142826772016854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A254859 (n + 1)).toNat

end

end A393388.P8693142826772016854

/-!
# A393394: Number of separable derangements on [n].

The programs for A393394, there is no canonical definition to state claims against.
-/

/-! ## A393394.P8559214294329700796

`A391197(A181832(n))+A391197(n)`
-/

namespace A393394.P8559214294329700796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391197 (A181832 n).toNat + A391197 n

end

end A393394.P8559214294329700796

/-! ## A393394.P4573306102873482397

`A318612(A011782(n))-A401365(n)`
-/

namespace A393394.P4573306102873482397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318612 (A011782 n).toNat - A401365 n

end

end A393394.P4573306102873482397

/-! ## A393394.P17436137290321372446

`or(A194701(A038376(n)), A391197(n))`
-/

namespace A393394.P17436137290321372446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A194701 (A038376 n).toNat) (A391197 n)

end

end A393394.P17436137290321372446

/-!
# A393395: Number of permutations of length n sortable by a (2,2)-stack.

The programs for A393395, there is no canonical definition to state claims against.
-/

/-! ## A393395.P5746168998517582967

`row(A025422(A187077(n+1)-col(n)))`
-/

namespace A393395.P5746168998517582967
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A025422 (A187077 (n + 1) - (SequenceMachineLib.triCol n : ℤ)).toNat).toNat

end

end A393395.P5746168998517582967

/-! ## A393395.P16282559809295998230

`∑[A340593(C(n+3, 7))]+A128088(n)/(n+1)`
-/

namespace A393395.P16282559809295998230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340593 (Nat.choose (n + 3) 7)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) + (A128088 n : ℚ) / (n + 1 : ℚ)

end

end A393395.P16282559809295998230

/-!
# A393396: Irregular triangle read by rows: the n-th row gives the list of d^(n/d) where d is a divisor of n.

The programs for A393396, there is no canonical definition to state claims against.
-/

/-! ## A393396.P1337395506257518719

`A027750(1+n)^A056538(n+1)`
-/

namespace A393396.P1337395506257518719
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027750 (1 + n) : ℚ) ^ (A056538 (n + 1) : ℤ)

end

end A393396.P1337395506257518719

/-! ## A393396.P13992038653831893761

`abs(A233773(n+1)^A056538(n+1))`
-/

namespace A393396.P13992038653831893761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A233773 (n + 1) : ℚ) ^ (A056538 (n + 1) : ℤ)|

end

end A393396.P13992038653831893761

/-! ## A393396.P11084775130011104749

`A027750(1+n)^-A233772(n+1)`
-/

namespace A393396.P11084775130011104749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A027750 (1 + n) : ℚ) ^ (-A233772 (n + 1) : ℤ)

end

end A393396.P11084775130011104749

/-! ## A393396.P11069877933568223811

`(A263730(2+n)+1)^A056538(n+1)`
-/

namespace A393396.P11069877933568223811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A263730 (2 + n) + 1 : ℚ) ^ (A056538 (n + 1) : ℤ)

end

end A393396.P11069877933568223811

/-! ## A393396.P8308338242221130910

`gcd(A000038(n), A233773(n+1))^A056538(n+1)`
-/

namespace A393396.P8308338242221130910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.gcd (A000038 n) (A233773 (n + 1)) : ℚ) ^ (A056538 (n + 1) : ℤ)

end

end A393396.P8308338242221130910

/-! ## A393396.P7822154705556939631

`((A397890(n+1)-A397890(n))/A056538(n+1))^A056538(n+1)`
-/

namespace A393396.P7822154705556939631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A397890 (n + 1) - A397890 n : ℚ) / (A056538 (n + 1) : ℚ)) ^ (A056538 (n + 1) : ℤ)

end

end A393396.P7822154705556939631

/-! ## A393396.P801979614501018615

`A127013(record[n%(A127013(n+1)+n)]+1)^A056538(n+1)`
-/

namespace A393396.P801979614501018615
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A127013 (n + 1) + (n : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127013 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat : ℚ) ^ (A056538 (n + 1) : ℤ)

end

end A393396.P801979614501018615

/-! ## A393396.P8671151621121802798

`A051129(A056534(n+1))`
-/

namespace A393396.P8671151621121802798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051129 (A056534 (n + 1)).toNat

end

end A393396.P8671151621121802798

/-!
# A393397: Irregular triangle read by rows: the n-th row gives the list of (n/d)^d where d is a divisor of n.

The programs for A393397, there is no canonical definition to state claims against.
-/

/-! ## A393397.P18376228350157508786

`A056538(n+1)^A027750(n+1)`
-/

namespace A393397.P18376228350157508786
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056538 (n + 1) : ℚ) ^ (A027750 (n + 1) : ℤ)

end

end A393397.P18376228350157508786

/-! ## A393397.P9352625696366855113

`A056538(n+1)^A233773(1+n)`
-/

namespace A393397.P9352625696366855113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056538 (n + 1) : ℚ) ^ (A233773 (1 + n) : ℤ)

end

end A393397.P9352625696366855113

/-! ## A393397.P530760479174569734

`A056538(n+1)^(A263730(2+n)+1)`
-/

namespace A393397.P530760479174569734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056538 (n + 1) : ℚ) ^ (A263730 (2 + n) + 1 : ℤ)

end

end A393397.P530760479174569734

/-! ## A393397.P6878462318264501964

`A056538(n+1)^(col(A056534(1+n)-1)+1)`
-/

namespace A393397.P6878462318264501964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) ^ (SequenceMachineLib.triCol (A056534 (1 + n) - 1).toNat + 1)

end

end A393397.P6878462318264501964

/-! ## A393397.P11868649684904568561

`A056538(n+1)^((A397890(n+1)-A397890(n))/A056538(n+1))`
-/

namespace A393397.P11868649684904568561
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A056538 (n + 1) : ℝ) ^ ((A397890 (n + 1) - A397890 n : ℚ) / (A056538 (n + 1) : ℚ) : ℝ)

end

end A393397.P11868649684904568561

/-! ## A393397.P3244764947758371346

`A004736(A056534(n+1))^A027750(n+1)`
-/

namespace A393397.P3244764947758371346
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (A056534 (n + 1)).toNat : ℚ) ^ (A027750 (n + 1) : ℤ)

end

end A393397.P3244764947758371346

/-! ## A393397.P6119139323076092212

`A004736(A056534(n+1))^A233773(1+n)`
-/

namespace A393397.P6119139323076092212
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004736 (A056534 (n + 1)).toNat : ℚ) ^ (A233773 (1 + n) : ℤ)

end

end A393397.P6119139323076092212

/-! ## A393397.P17195306204440607271

`A056538(n+1)^A127013(record[n%(A127013(n+1)+n)]+1)`
-/

namespace A393397.P17195306204440607271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A127013 (n + 1) + (n : ℤ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056538 (n + 1) : ℚ) ^ (A127013 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat : ℤ)

end

end A393397.P17195306204440607271

/-! ## A393397.P10999588577286336775

`A051128(A056534(n+1))`
-/

namespace A393397.P10999588577286336775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051128 (A056534 (n + 1)).toNat

end

end A393397.P10999588577286336775

/-! ## A393397.P9389869183252196811

`A056538(n+1)*A213919(n+1)`
-/

namespace A393397.P9389869183252196811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056538 (n + 1) * A213919 (n + 1)

end

end A393397.P9389869183252196811

/-!
# A393398: Positions of primes in A391972.

The programs for A393398, there is no canonical definition to state claims against.
-/

/-! ## A393398.P7790064073701317081

`A087128(n+1)+n+1`
-/

namespace A393398.P7790064073701317081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087128 (n + 1) + (n + 1 : ℤ)

end

end A393398.P7790064073701317081

/-! ## A393398.P17989474908181758996

`1+A087128(1+n)+n`
-/

namespace A393398.P17989474908181758996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A087128 (1 + n) + (n : ℤ)

end

end A393398.P17989474908181758996

/-! ## A393398.P11724844158186538191

`A087129(n)+a(n-1)+1` with `a(0)=2`
-/

namespace A393398.P11724844158186538191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A087129 n + (a (n - 1) + 1)

end

end A393398.P11724844158186538191

/-! ## A393398.P5374928401914845533

`A020725(A087128(n+1)+n)`
-/

namespace A393398.P5374928401914845533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A087128 (n + 1) + (n : ℤ)).toNat

end

end A393398.P5374928401914845533

/-! ## A393398.P1914274962353904116

`eq[A043545(n), A391972(n+1)]`
-/

namespace A393398.P1914274962353904116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P1914274962353904116

/-! ## A393398.P843619904071710028

`eq[A054977(n), A391972(n+1)]`
-/

namespace A393398.P843619904071710028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P843619904071710028

/-! ## A393398.P15659848648104112196

`eq[A057427(n), A391972(n+1)]`
-/

namespace A393398.P15659848648104112196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P15659848648104112196

/-! ## A393398.P4098109781207126451

`eq[A157928(n), A391972(n+1)]`
-/

namespace A393398.P4098109781207126451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157928 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P4098109781207126451

/-! ## A393398.P11339405420020216313

`eq[A158388(n), A391972(n+1)]`
-/

namespace A393398.P11339405420020216313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P11339405420020216313

/-! ## A393398.P17868345981771142139

`eq[A132126(n+1), A391972(n+1)]`
-/

namespace A393398.P17868345981771142139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P17868345981771142139

/-! ## A393398.P17533485563851590220

`eq[A205007(n+1), A391972(n+1)]`
-/

namespace A393398.P17533485563851590220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205007 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P17533485563851590220

/-! ## A393398.P10247290304199678467

`eq[A205375(n+1), A391972(n+1)]`
-/

namespace A393398.P10247290304199678467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A205375 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P10247290304199678467

/-! ## A393398.P12948235015154387580

`eq[A267084(n+1), A391972(n+1)]`
-/

namespace A393398.P12948235015154387580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267084 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P12948235015154387580

/-! ## A393398.P12367819614824218057

`eq[A288132(n+1), A391972(n+1)]`
-/

namespace A393398.P12367819614824218057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288132 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391972 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A393398.P12367819614824218057

