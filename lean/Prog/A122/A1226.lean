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
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A122600: Expansion of 1/(1 + 3*x - 4*x^2 + x^3).

The programs for A122600, the canonical program `A122600.P12991790900626699263` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122600 has offset 0).

The definition of A122600 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+3x-4x^2+x^3))` (program `A122600.P12991790900626699263`, by `A122600.P12991790900626699263.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122600.P12991790900626699263

`ogf(1/(1+3x-4x^2+x^3))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122600

/-- `ogf(1/(1+3x-4x^2+x^3))` -/
def P12991790900626699263.Spec : Prop :=
  ∀ n, P12991790900626699263.a n = A122600 n

theorem P12991790900626699263.correct : P12991790900626699263.Spec := by
  intro n
  simp only [A122600]

end A122600

/-! ## A122600.P18288422734228398750

`(-1)^n*(6*A215076(n+4)-21*A215076(n+3)-13*A215076(n+2))/7`
-/

namespace A122600.P18288422734228398750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((-1) ^ n * (6 * A215076 (n + 4) - 21 * A215076 (n + 3) - 13 * A215076 (n + 2)) : ℚ) / 7

end

end A122600.P18288422734228398750

namespace A122600

/-- `(-1)^n*(6*A215076(n+4)-21*A215076(n+3)-13*A215076(n+2))/7` -/
def P18288422734228398750.Spec : Prop :=
  ∀ n, P18288422734228398750.a n = (A122600 n : ℚ)

end A122600

/-! ## A122600.P13318085170701816485

`(-1)^n*∑{#}[n, C(n+#+2, 3*#+2)*7^#]`
-/

namespace A122600.P13318085170701816485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + k + 2) (3 * k + 2) * 7 ^ k : ℕ) : ℤ)

end

end A122600.P13318085170701816485

namespace A122600

/-- `(-1)^n*∑{#}[n, C(n+#+2, 3*#+2)*7^#]` -/
def P13318085170701816485.Spec : Prop :=
  ∀ n, P13318085170701816485.a n = A122600 n

end A122600

/-! ## A122600.P7080849415042134670

`∑[(-1)^n*A181879(n+1)]`
-/

namespace A122600.P7080849415042134670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A181879 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122600.P7080849415042134670

namespace A122600

/-- `∑[(-1)^n*A181879(n+1)]` -/
def P7080849415042134670.Spec : Prop :=
  ∀ n, P7080849415042134670.a n = A122600 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7080849415042134670.correct : P7080849415042134670.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122600] [A122600.P7080849415042134670.f1, A122600.P7080849415042134670.a, A122600.P12991790900626699263.a] [A181879, A181879.P13440356320317614765.a]

end A122600

/-!
# A122601: a(n)=(n-th prime +1) modulo 7.

The programs for A122601, the canonical program `A122601.P8014086006389040860` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122601 has offset 1).

The definition of A122601 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122601.P8014086006389040860

`(A000040(n+1)+1)%7`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122601

/-- `(A000040(n+1)+1)%7` -/
def P8014086006389040860.Spec : Prop :=
  ∀ n, P8014086006389040860.a n = A122601 (n + 1)

theorem P8014086006389040860.correct : P8014086006389040860.Spec := by
  intro n
  simp only [A122601, Nat.add_sub_cancel]

end A122601

/-! ## A122601.P2149472465309641032

`(A039705(n+1)+1)%7`
-/

namespace A122601.P2149472465309641032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039705 (n + 1) + 1) 7

end

end A122601.P2149472465309641032

namespace A122601

/-- `(A039705(n+1)+1)%7` -/
def P2149472465309641032.Spec : Prop :=
  ∀ n, P2149472465309641032.a n = A122601 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2149472465309641032.correct : P2149472465309641032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122601] [A122601.P2149472465309641032.a, A122601.P8014086006389040860.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A039705, A039705.P13278229591068607269.a]

end A122601

/-! ## A122601.P2067976705948516877

`A008864(1+n)%7`
-/

namespace A122601.P2067976705948516877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008864 (1 + n)) 7

end

end A122601.P2067976705948516877

namespace A122601

/-- `A008864(1+n)%7` -/
def P2067976705948516877.Spec : Prop :=
  ∀ n, P2067976705948516877.a n = A122601 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2067976705948516877.correct : P2067976705948516877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122601] [A122601.P2067976705948516877.a, A122601.P8014086006389040860.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a]

end A122601

/-! ## A122601.P3136715737487824583

`A028815(n+1)%7`
-/

namespace A122601.P3136715737487824583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A028815 (n + 1)) 7

end

end A122601.P3136715737487824583

namespace A122601

/-- `A028815(n+1)%7` -/
def P3136715737487824583.Spec : Prop :=
  ∀ n, P3136715737487824583.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P15331429062627654825

`A175224(n+1)%7`
-/

namespace A122601.P15331429062627654825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175224 (n + 1)) 7

end

end A122601.P15331429062627654825

namespace A122601

/-- `A175224(n+1)%7` -/
def P15331429062627654825.Spec : Prop :=
  ∀ n, P15331429062627654825.a n = A122601 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15331429062627654825.correct : P15331429062627654825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122601] [A122601.P15331429062627654825.a, A122601.P8014086006389040860.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A175224, A175224.P1386793928636688251.a]

end A122601

/-! ## A122601.P2880665804147470178

`A240068(n+1)%7`
-/

namespace A122601.P2880665804147470178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A240068 (n + 1)) 7

end

end A122601.P2880665804147470178

namespace A122601

/-- `A240068(n+1)%7` -/
def P2880665804147470178.Spec : Prop :=
  ∀ n, P2880665804147470178.a n = A122601 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2880665804147470178.correct : P2880665804147470178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122601] [A122601.P2880665804147470178.a, A122601.P8014086006389040860.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A240068, A240068.P6814075163463490224.a, A008864, A008864.P9177617808325052279.a]

end A122601

/-! ## A122601.P779011164073944246

`sqrt(A110833(n+1))%7`
-/

namespace A122601.P779011164073944246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A110833 (n + 1) : ℝ))) 7

end

end A122601.P779011164073944246

namespace A122601

/-- `sqrt(A110833(n+1))%7` -/
def P779011164073944246.Spec : Prop :=
  ∀ n, P779011164073944246.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P2450967897062240771

`∑[A125266(n+1)]%7`
-/

namespace A122601.P2450967897062240771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125266 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 7

end

end A122601.P2450967897062240771

namespace A122601

/-- `∑[A125266(n+1)]%7` -/
def P2450967897062240771.Spec : Prop :=
  ∀ n, P2450967897062240771.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P16409508803901575527

`(Δ[A007504(n)]+1)%7`
-/

namespace A122601.P16409508803901575527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n + 1) 7

end

end A122601.P16409508803901575527

namespace A122601

/-- `(Δ[A007504(n)]+1)%7` -/
def P16409508803901575527.Spec : Prop :=
  ∀ n, P16409508803901575527.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P18016851303399947396

`A010876(A039712(n+1)+1)`
-/

namespace A122601.P18016851303399947396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010876 (A039712 (n + 1) + 1).toNat

end

end A122601.P18016851303399947396

namespace A122601

/-- `A010876(A039712(n+1)+1)` -/
def P18016851303399947396.Spec : Prop :=
  ∀ n, P18016851303399947396.a n = A122601 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18016851303399947396.correct : P18016851303399947396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122601] [A122601.P18016851303399947396.a, A122601.P8014086006389040860.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A010876, A010876.P890353537978076798.a, A039712, A039712.P4777749648613116212.a]

end A122601

/-! ## A122601.P3500199799266798883

`A299763(n+2)%7`
-/

namespace A122601.P3500199799266798883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A299763 (n + 2)) 7

end

end A122601.P3500199799266798883

namespace A122601

/-- `A299763(n+2)%7` -/
def P3500199799266798883.Spec : Prop :=
  ∀ n, P3500199799266798883.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P15033834776399671202

`record[A000010(n+1)+2]%7`
-/

namespace A122601.P15033834776399671202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 7

end

end A122601.P15033834776399671202

namespace A122601

/-- `record[A000010(n+1)+2]%7` -/
def P15033834776399671202.Spec : Prop :=
  ∀ n, P15033834776399671202.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P5060438269645555410

`record[A006530(n+2)+1]%7`
-/

namespace A122601.P5060438269645555410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 7

end

end A122601.P5060438269645555410

namespace A122601

/-- `record[A006530(n+2)+1]%7` -/
def P5060438269645555410.Spec : Prop :=
  ∀ n, P5060438269645555410.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P17198322672719713236

`record[A020639(n+2)+1]%7`
-/

namespace A122601.P17198322672719713236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) 7

end

end A122601.P17198322672719713236

namespace A122601

/-- `record[A020639(n+2)+1]%7` -/
def P17198322672719713236.Spec : Prop :=
  ∀ n, P17198322672719713236.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P15894844196855855611

`record[(n+3)/A001222(n+2)]%7`
-/

namespace A122601.P15894844196855855611
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / (A001222 (n + 2) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))) 7

end

end A122601.P15894844196855855611

namespace A122601

/-- `record[(n+3)/A001222(n+2)]%7` -/
def P15894844196855855611.Spec : Prop :=
  ∀ n, P15894844196855855611.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P3230267758277634102

`A000203(eq[n+2, A000203(n+1)]+1)%7`
-/

namespace A122601.P3230267758277634102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)) 7

end

end A122601.P3230267758277634102

namespace A122601

/-- `A000203(eq[n+2, A000203(n+1)]+1)%7` -/
def P3230267758277634102.Spec : Prop :=
  ∀ n, P3230267758277634102.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P16292725420235282925

`A000203(lt[A000010(n+1), A020639(n+1)]+1)%7`
-/

namespace A122601.P16292725420235282925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1)) 7

end

end A122601.P16292725420235282925

namespace A122601

/-- `A000203(lt[A000010(n+1), A020639(n+1)]+1)%7` -/
def P16292725420235282925.Spec : Prop :=
  ∀ n, P16292725420235282925.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P11860429500024201832

`A105826(A000040(n+1))`
-/

namespace A122601.P11860429500024201832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105826 (A000040 (n + 1)).toNat

end

end A122601.P11860429500024201832

namespace A122601

/-- `A105826(A000040(n+1))` -/
def P11860429500024201832.Spec : Prop :=
  ∀ n, P11860429500024201832.a n = A122601 (n + 1)

end A122601

/-! ## A122601.P8398907599302618899

`A010876(A008864(n+1))`
-/

namespace A122601.P8398907599302618899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010876 (A008864 (n + 1)).toNat

end

end A122601.P8398907599302618899

namespace A122601

/-- `A010876(A008864(n+1))` -/
def P8398907599302618899.Spec : Prop :=
  ∀ n, P8398907599302618899.a n = A122601 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8398907599302618899.correct : P8398907599302618899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122601] [A122601.P8398907599302618899.a, A122601.P8014086006389040860.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A008864, A008864.P9177617808325052279.a, A010876, A010876.P890353537978076798.a]

end A122601

/-! ## A122601.P14521415587613361414

`A133877(A272470(n+1))`
-/

namespace A122601.P14521415587613361414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133877 (A272470 (n + 1)).toNat

end

end A122601.P14521415587613361414

namespace A122601

/-- `A133877(A272470(n+1))` -/
def P14521415587613361414.Spec : Prop :=
  ∀ n, P14521415587613361414.a n = A122601 (n + 1)

end A122601

/-!
# A122602: a(1) = 1; a(2) = 0; a(3) = 0; a(4) = 0; a(5) = 0; a(6) = 0; a(7) = 0; a(8) = 0; a(9) = 0; a(10) = 0; a(n) = a(n - 1) + 9a(n - 2) - 8a(n - 3) - 28a(n - 4) + 21a(n - 5) + 35a(n - 6) - 20a(n - 7) - 15a(n - 8) + 5a(n - 9) + a(n - 10) for n >= 11.

The programs for A122602, the canonical program `A122602.P16001189163401569011` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122602 has offset 1).

The definition of A122602 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122602.P16001189163401569011

`ogf((1-x-9x^2+8x^3+28x^4-21x^5-35x^6+20x^7+15x^8-5x^9)/(1-x-9x^2+8x^3+28x^4-21x^5-35x^6+20x^7+15x^8-5x^9-x^10))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122602

/-- `ogf((1-x-9x^2+8x^3+28x^4-21x^5-35x^6+20x^7+15x^8-5x^9)/(1-x-9x^2+8x^3+28x^4-21x^5-35x^6+20x^7+15x^8-5x^9-x^10))` -/
def P16001189163401569011.Spec : Prop :=
  ∀ n, P16001189163401569011.a n = A122602 (n + 1)

theorem P16001189163401569011.correct : P16001189163401569011.Spec := by
  intro n
  simp only [A122602, Nat.add_sub_cancel]

end A122602

/-!
# A122603: Expansion of x*(1-42*x+650*x^2-4477*x^3+12896*x^4-11417*x^5+2675*x^6+110*x^7) / ( 1-43*x+691*x^2-5146*x^3+17903*x^4-25954*x^5+11826*x^6-876*x^7+x^8 ).

The programs for A122603, there is no canonical definition to state claims against.
-/

/-! ## A122603.P4006537348493843425

`A183534(A336128(n²))`
-/

namespace A122603.P4006537348493843425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183534 (A336128 (n ^ 2)).toNat

end

end A122603.P4006537348493843425

/-!
# A122604: Expansion of x*(x^3+3*x^2-1)*(5*x^4-5*x^2+1) / ( -1+x+8*x^2-7*x^3-21*x^4+15*x^5+20*x^6-10*x^7-5*x^8+x^9 ).

The programs for A122604, the canonical program `A122604.P2085497268592190204` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122604 has offset 1).

The definition of A122604 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-8x^2-x^3+20x^4+5x^5-15x^6-5x^7)/(1-x-8x^2+7x^3+21x^4-15x^5-20x^6+10x^7+5x^8-x^9))` (program `A122604.P2085497268592190204`, by `A122604.P2085497268592190204.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122604.P2085497268592190204

`ogf((1-8x^2-x^3+20x^4+5x^5-15x^6-5x^7)/(1-x-8x^2+7x^3+21x^4-15x^5-20x^6+10x^7+5x^8-x^9))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122604

/-- `ogf((1-8x^2-x^3+20x^4+5x^5-15x^6-5x^7)/(1-x-8x^2+7x^3+21x^4-15x^5-20x^6+10x^7+5x^8-x^9))` -/
def P2085497268592190204.Spec : Prop :=
  ∀ n, P2085497268592190204.a n = A122604 (n + 1)

theorem P2085497268592190204.correct : P2085497268592190204.Spec := by
  intro n
  simp only [A122604, Nat.add_sub_cancel]

end A122604

/-!
# A122605: Expansion of -x*(2*x - 1)*(2*x^2 - 1)*(x^3 + 2*x^2 - x - 1)/((x - 1)*(x^2 + x - 1)*(x^4 - 4*x^3 - 4*x^2 + x + 1)).

The programs for A122605, the canonical program `A122605.P16729142230297086479` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122605 has offset 1).

The definition of A122605 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x-6x^2+5x^3+10x^4-6x^5-4x^6)/(1-x-6x^2+5x^3+10x^4-6x^5-4x^6+x^7))` (program `A122605.P16729142230297086479`, by `A122605.P16729142230297086479.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122605.P16729142230297086479

`ogf((1-x-6x^2+5x^3+10x^4-6x^5-4x^6)/(1-x-6x^2+5x^3+10x^4-6x^5-4x^6+x^7))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122605

/-- `ogf((1-x-6x^2+5x^3+10x^4-6x^5-4x^6)/(1-x-6x^2+5x^3+10x^4-6x^5-4x^6+x^7))` -/
def P16729142230297086479.Spec : Prop :=
  ∀ n, P16729142230297086479.a n = A122605 (n + 1)

theorem P16729142230297086479.correct : P16729142230297086479.Spec := by
  intro n
  simp only [A122605, Nat.add_sub_cancel]

end A122605

/-!
# A122606: n^(n+1) mod 7.

The programs for A122606, the canonical program `A122606.P7186416731365984409` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122606 has offset 0).

The definition of A122606 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^(n+1))%7` (program `A122606.P7186416731365984409`, by `A122606.P7186416731365984409.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122606.P7186416731365984409

`(n^(n+1))%7`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122606

/-- `(n^(n+1))%7` -/
def P7186416731365984409.Spec : Prop :=
  ∀ n, (P7186416731365984409.a n : ℤ) = A122606 n

theorem P7186416731365984409.correct : P7186416731365984409.Spec := by
  intro n
  simp only [A122606]

end A122606

/-!
# A122607: Expansion of x*(8*x^5 + 5*x^4 - x^3 - 5*x^2 - 1)/(x^6 + 3*x^5 + 6*x^4 + 4*x^3 - 5*x^2 + x - 1).

The programs for A122607, the canonical program `A122607.P9333345527078079918` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122607 has offset 1).

The definition of A122607 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+5x^2+x^3-5x^4-8x^5)/(1-x+5x^2-4x^3-6x^4-3x^5-x^6))` (program `A122607.P9333345527078079918`, by `A122607.P9333345527078079918.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122607.P9333345527078079918

`ogf((1+5x^2+x^3-5x^4-8x^5)/(1-x+5x^2-4x^3-6x^4-3x^5-x^6))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122607

/-- `ogf((1+5x^2+x^3-5x^4-8x^5)/(1-x+5x^2-4x^3-6x^4-3x^5-x^6))` -/
def P9333345527078079918.Spec : Prop :=
  ∀ n, P9333345527078079918.a n = A122607 (n + 1)

theorem P9333345527078079918.correct : P9333345527078079918.Spec := by
  intro n
  simp only [A122607, Nat.add_sub_cancel]

end A122607

/-!
# A122608: a(1) = 1; a(2) = 1; a(3) = 1; a(4) = 1; a(5) = 1; a(n) = a(n-1)+4a(n-2)-3a(n-3)-3a(n-4)+a(n-5) for n >= 6.

The programs for A122608, the canonical program `A122608.P17699599595434395322` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122608 has offset 1).

The definition of A122608 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` (program `A122608.P17699599595434395322`, by `A122608.P17699599595434395322.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122608.P17916453554483219770

`ogf((1-4x^2-x^3+2x^4)/(1-x-4x^2+3x^3+3x^4-x^5))`
-/

namespace A122608.P17916453554483219770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4, -1, 2] [1, -1, -4, 3, 3, -1] n

end

end A122608.P17916453554483219770

namespace A122608

/-- `ogf((1-4x^2-x^3+2x^4)/(1-x-4x^2+3x^3+3x^4-x^5))` -/
def P17916453554483219770.Spec : Prop :=
  ∀ n, P17916453554483219770.a n = A122608 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17916453554483219770.correct : P17916453554483219770.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122608, Nat.add_sub_cancel, A122608.P17916453554483219770.a, A122608.P17699599595434395322.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A122608

/-! ## A122608.P17699599595434395322

`a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122608

/-- `a(n-1)+4*a(n-2)-3*a(n-3)-3*a(n-4)+a(n-5)` -/
def P17699599595434395322.Spec : Prop :=
  ∀ n, P17699599595434395322.a n = A122608 (n + 1)

theorem P17699599595434395322.correct : P17699599595434395322.Spec := by
  intro n
  simp only [A122608, Nat.add_sub_cancel]

end A122608

/-! ## A122608.P14563319600665428311

`2-∑[A231182(n)]`
-/

namespace A122608.P14563319600665428311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231182 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122608.P14563319600665428311

namespace A122608

/-- `2-∑[A231182(n)]` -/
def P14563319600665428311.Spec : Prop :=
  ∀ n, P14563319600665428311.a n = A122608 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14563319600665428311.correct : P14563319600665428311.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122608] [A122608.P14563319600665428311.f1, A122608.P14563319600665428311.a, A122608.P17699599595434395322.a] [A231182, A231182.P7788856237588391447.a]

end A122608

/-! ## A122608.P9570554794022255985

`∑[A231182(n)*A260196(n)]`
-/

namespace A122608.P9570554794022255985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231182 n * A260196 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122608.P9570554794022255985

namespace A122608

/-- `∑[A231182(n)*A260196(n)]` -/
def P9570554794022255985.Spec : Prop :=
  ∀ n, P9570554794022255985.a n = A122608 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9570554794022255985.correct : P9570554794022255985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122608] [A122608.P9570554794022255985.f1, A122608.P9570554794022255985.a, A122608.P17699599595434395322.a] [A231182, A231182.P7788856237588391447.a, A260196, A260196.P12598155231434087214.a]

end A122608

/-! ## A122608.P15291570308502529566

`a(A023443(n))-A231182(n)` with `a(0)=1`
-/

namespace A122608.P15291570308502529566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (A023443 n).toNat - A231182 n

end

end A122608.P15291570308502529566

namespace A122608

/-- `a(A023443(n))-A231182(n)` -/
def P15291570308502529566.Spec : Prop :=
  ∀ n, P15291570308502529566.a n = A122608 (n + 1)

end A122608

/-! ## A122608.P16809113232453212525

`∑[-(A158388(n)*A231182(n))]`
-/

namespace A122608.P16809113232453212525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A158388 n * A231182 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122608.P16809113232453212525

namespace A122608

/-- `∑[-(A158388(n)*A231182(n))]` -/
def P16809113232453212525.Spec : Prop :=
  ∀ n, P16809113232453212525.a n = A122608 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P16809113232453212525.correct : P16809113232453212525.Spec := by
  sequence_tactic Tactics.window7_closers_references [A122608] [A122608.P16809113232453212525.f1, A122608.P16809113232453212525.a, A122608.P17699599595434395322.a] [A158388, A158388.P823335204625964685.a, A231182, A231182.P7788856237588391447.a]

end A122608

/-! ## A122608.P4216518939342451694

`a(n-1)-A231182(A028310(n))` with `a(0)=1`
-/

namespace A122608.P4216518939342451694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A231182 (A028310 n).toNat

end

end A122608.P4216518939342451694

namespace A122608

/-- `a(n-1)-A231182(A028310(n))` -/
def P4216518939342451694.Spec : Prop :=
  ∀ n, P4216518939342451694.a n = A122608 (n + 1)

end A122608

/-! ## A122608.P9182528707879109032

`a(n-1)-A231182(A233583(n+1))` with `a(0)=1`
-/

namespace A122608.P9182528707879109032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - A231182 (A233583 (n + 1)).toNat

end

end A122608.P9182528707879109032

namespace A122608

/-- `a(n-1)-A231182(A233583(n+1))` -/
def P9182528707879109032.Spec : Prop :=
  ∀ n, P9182528707879109032.a n = A122608 (n + 1)

end A122608

/-! ## A122608.P9609313693719395146

`2*A223940(n)-∑[A223940(n)]`
-/

namespace A122608.P9609313693719395146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223940 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A223940 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122608.P9609313693719395146

namespace A122608

/-- `2*A223940(n)-∑[A223940(n)]` -/
def P9609313693719395146.Spec : Prop :=
  ∀ n, P9609313693719395146.a n = A122608 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9609313693719395146.correct : P9609313693719395146.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122608] [A122608.P9609313693719395146.f1, A122608.P9609313693719395146.a, A122608.P17699599595434395322.a] [A223940, A223940.P712283430766083117.a]

end A122608

/-!
# A122609: Product of the first n 5-almost primes (A014614), divided by product of the first n primes, rounded down.

The programs for A122609, the canonical program `A122609.P7320944427291612846` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122609 has offset 1).

The definition of A122609 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 248 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122609.P5762438614149472526

`floor(A122123(n+1)/A002110(n+1))`
-/

namespace A122609.P5762438614149472526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A122123 (n + 1) : ℚ) / (A002110 (n + 1) : ℚ)⌋

end

end A122609.P5762438614149472526

namespace A122609

/-- `floor(A122123(n+1)/A002110(n+1))` -/
def P5762438614149472526.Spec : Prop :=
  ∀ n, P5762438614149472526.a n = A122609 (n + 1)

end A122609

/-! ## A122609.P7320944427291612846

`floor(∏[A014614(n+1)/A000040(n+1)])`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A122609

/-- `floor(∏[A014614(n+1)/A000040(n+1)])` -/
def P7320944427291612846.Spec : Prop :=
  ∀ n, P7320944427291612846.a n = A122609 (n + 1)

theorem P7320944427291612846.correct : P7320944427291612846.Spec := by
  intro n
  simp only [A122609, Nat.add_sub_cancel]

end A122609

/-!
# A122611: G.f.: 1/(1 - 7 x + 15 x^2 - 6 x^3 - 11 x^4 + 6 x^5 + x^6).

The programs for A122611, there is no canonical definition to state claims against.
-/

/-! ## A122611.P5104555373312789709

`or(A301554(2*n), A371384(7^n))`
-/

namespace A122611.P5104555373312789709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A301554 (2 * n)) (A371384 (7 ^ n))

end

end A122611.P5104555373312789709

/-!
# A122613: Integers 1 through n written in primorial base, summed as if decimal.

The programs for A122613, there is no canonical definition to state claims against.
-/

/-! ## A122613.P4981309439941927964

`∑[A049345(1+n)]`
-/

namespace A122613.P4981309439941927964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122613.P4981309439941927964

/-! ## A122613.P16352196800782087035

`A049345(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A122613.P16352196800782087035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A049345 (n + 1) + a (n - 1)

end

end A122613.P16352196800782087035

/-! ## A122613.P10319863948252442903

`∑[record[A049345(A027656(n))]]`
-/

namespace A122613.P10319863948252442903
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 (A027656 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122613.P10319863948252442903

/-! ## A122613.P9212416183945938664

`∑[record[A049345(A057979(n))]]`
-/

namespace A122613.P9212416183945938664
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 (A057979 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122613.P9212416183945938664

/-! ## A122613.P503706027389221692

`∑[record[A049345(A134478(n))]]`
-/

namespace A122613.P503706027389221692
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049345 (A134478 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122613.P503706027389221692

/-!
# A122614: Sums of 4th powers of primes.

The programs for A122614, there is no canonical definition to state claims against.
-/

/-! ## A122614.P4247868519731121393

`lt[A217558(round(acot(n)+n)), n/4+3]`
-/

namespace A122614.P4247868519731121393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217558 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 4 + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f2 j) n

end

end A122614.P4247868519731121393

/-!
# A122615: Largest integer which cannot be written as a sum of n-th powers of primes.

The programs for A122615, there is no canonical definition to state claims against.
-/

/-! ## A122615.P12646749283778075805

`ceil(7^n/2)-A000005(A041147(n))`
-/

namespace A122615.P12646749283778075805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(7 ^ n : ℚ) / 2⌉ - A000005 (A041147 n).toNat

end

end A122615.P12646749283778075805

/-!
# A122616: Sums of 5th powers of primes.

The programs for A122616, there is no canonical definition to state claims against.
-/

/-! ## A122616.P17508272897572107223

`∩[A314753(n), A317534(n+1)]`
-/

namespace A122616.P17508272897572107223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314753 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122616.P17508272897572107223

/-! ## A122616.P5732513086197635361

`∩[A317534(n+1), A339840(n+1)]`
-/

namespace A122616.P5732513086197635361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317534 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339840 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122616.P5732513086197635361

/-! ## A122616.P13290590442133780715

`A339840(A278062(n+1)+A020639(n!))`
-/

namespace A122616.P13290590442133780715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339840 (A278062 (n + 1) + A020639 (Nat.factorial n)).toNat

end

end A122616.P13290590442133780715

/-! ## A122616.P17959408445365615670

`∩[A339840(n+1), A364168(n+1)]`
-/

namespace A122616.P17959408445365615670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339840 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364168 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122616.P17959408445365615670

/-!
# A122618: a(n) = n_n, where "N_b" denotes "N read in base b": if N = Sum c_i 10^i then N_b = Sum c_i b^i.

The programs for A122618, there is no canonical definition to state claims against.
-/

/-! ## A122618.P1745230465968492219

`∪[A122642(n+1), A122643(n+1)]`
-/

namespace A122618.P1745230465968492219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122642 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122643 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A122618.P1745230465968492219

/-! ## A122618.P15681251999968769130

`∑[A216455(Δ[(n-10)*floor(n/10)+n])]`
-/

namespace A122618.P15681251999968769130
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 10) * ⌊(n : ℚ) / 10⌋ + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216455 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122618.P15681251999968769130

/-! ## A122618.P18139568840870910998

`A122620(n+1)-A102684(n)`
-/

namespace A122618.P18139568840870910998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122620 (n + 1) - A102684 n

end

end A122618.P18139568840870910998

/-! ## A122618.P13519937189242304181

`A122620(n+1)-A061217(n+1)`
-/

namespace A122618.P13519937189242304181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122620 (n + 1) - A061217 (n + 1)

end

end A122618.P13519937189242304181

/-! ## A122618.P8833825026062449566

`A122625(n+1)%A060798(n+1)`
-/

namespace A122618.P8833825026062449566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122625 (n + 1)) (A060798 (n + 1))

end

end A122618.P8833825026062449566

/-!
# A122619: n_{2n}.

The programs for A122619, there is no canonical definition to state claims against.
-/

/-! ## A122619.P137161038467561345

`∑[Δ[2*(n-5)*A059995(n)]+1]`
-/

namespace A122619.P137161038467561345
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n : ℤ) - 5) * A059995 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122619.P137161038467561345

/-! ## A122619.P2388395942674359354

`A122620(1+n)+n*A102684(n)`
-/

namespace A122619.P2388395942674359354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122620 (1 + n) + (n : ℤ) * A102684 n

end

end A122619.P2388395942674359354

/-! ## A122619.P8467360074959661140

`2*A083292(n+1)-A010879(n+1)`
-/

namespace A122619.P8467360074959661140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A083292 (n + 1) - A010879 (n + 1)

end

end A122619.P8467360074959661140

/-! ## A122619.P14482633307039615877

`A122620(n+1)+n*A061217(n+1)`
-/

namespace A122619.P14482633307039615877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122620 (n + 1) + (n : ℤ) * A061217 (n + 1)

end

end A122619.P14482633307039615877

/-! ## A122619.P1868731876811353948

`A102684(n)*A117804(n+1)+1+n`
-/

namespace A122619.P1868731876811353948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102684 n * A117804 (n + 1) + 1 + (n : ℤ)

end

end A122619.P1868731876811353948

/-! ## A122619.P4273188366613146134

`A054899(n+1)*A117804(n+1)+n+1`
-/

namespace A122619.P4273188366613146134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054899 (n + 1) * A117804 (n + 1) + (n + 1 : ℤ)

end

end A122619.P4273188366613146134

/-! ## A122619.P9822848046152888590

`A005843(A083292(n+1))-A010879(n+1)`
-/

namespace A122619.P9822848046152888590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A083292 (n + 1)).toNat - A010879 (n + 1)

end

end A122619.P9822848046152888590

/-! ## A122619.P8627788097820227936

`A005843(A122620(n+1))-A081594(n+1)`
-/

namespace A122619.P8627788097820227936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A122620 (n + 1)).toNat - A081594 (n + 1)

end

end A122619.P8627788097820227936

/-! ## A122619.P16883961783345717032

`A122618(n+1)+A122618(n+1)-A010879(n+1)`
-/

namespace A122619.P16883961783345717032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 1) + (A122618 (n + 1) - A010879 (n + 1))

end

end A122619.P16883961783345717032

/-!
# A122620: a(n) = n_{n+1}.

The programs for A122620, there is no canonical definition to state claims against.
-/

/-! ## A122620.P10954204826556560978

`A122618(n+1)+floor((n+1)/10)`
-/

namespace A122620.P10954204826556560978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 1) + ⌊(n + 1 : ℚ) / 10⌋

end

end A122620.P10954204826556560978

/-! ## A122620.P13534061768193028581

`A102684(n)+A083292(n+1)`
-/

namespace A122620.P13534061768193028581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102684 n + A083292 (n + 1)

end

end A122620.P13534061768193028581

/-! ## A122620.P10828208190893351969

`∑[A102683(n)+Δ[A083292(n)]]`
-/

namespace A122620.P10828208190893351969
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122620.P10828208190893351969

/-! ## A122620.P17846626978891098325

`A083292(n+1)+∑[A102683(n)]`
-/

namespace A122620.P17846626978891098325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122620.P17846626978891098325

/-! ## A122620.P1503781845416896434

`A083292(n+1)+A054899(n+1)`
-/

namespace A122620.P1503781845416896434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 (n + 1) + A054899 (n + 1)

end

end A122620.P1503781845416896434

/-!
# A122621: a(n) = n_prime(n).

The programs for A122621, there is no canonical definition to state claims against.
-/

/-! ## A122621.P5606269920267988410

`A007953(n+1)+A006093(n+1)*A102684(n)`
-/

namespace A122621.P5606269920267988410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (n + 1) + A006093 (n + 1) * A102684 n

end

end A122621.P5606269920267988410

/-! ## A122621.P13548782493177969018

`eq[A034380(A039599(n)), A123895(n)]`
-/

namespace A122621.P13548782493177969018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034380 (A039599 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A122621.P13548782493177969018

/-! ## A122621.P5662629570278821008

`eq[A001221(A142240(n+1)), A111633(n)]`
-/

namespace A122621.P5662629570278821008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A142240 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111633 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A122621.P5662629570278821008

/-! ## A122621.P14871873049052176758

`eq[A000007(n), A319387(A238007(n+1))]`
-/

namespace A122621.P14871873049052176758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319387 (A238007 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A122621.P14871873049052176758

/-! ## A122621.P1445442320872134809

`eq[A000038(n), A319387(A238007(n+1))]`
-/

namespace A122621.P1445442320872134809
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319387 (A238007 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A122621.P1445442320872134809

/-!
# A122622: a(n) = prime(n)_prime(n).

The programs for A122622, there is no canonical definition to state claims against.
-/

/-! ## A122622.P6191633444918676574

`A122618(p?[comp[n²]])`
-/

namespace A122622.P6191633444918676574
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A122622.P6191633444918676574

/-!
# A122623: {2^n}_{2^n}.

The programs for A122623, there is no canonical definition to state claims against.
-/

/-! ## A122623.P3434434232691262327

`A122618(2^(n+1))`
-/

namespace A122623.P3434434232691262327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (2 ^ (n + 1))

end

end A122623.P3434434232691262327

/-! ## A122623.P1858989095329686015

`record[A122618(2^abs(1-n))]`
-/

namespace A122623.P1858989095329686015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (|1 - (n : ℤ)| : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122623.P1858989095329686015

/-! ## A122623.P6657593988100148487

`A122618(A151821(n+1))+A000007(n)`
-/

namespace A122623.P6657593988100148487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A151821 (n + 1)).toNat + A000007 n

end

end A122623.P6657593988100148487

/-! ## A122623.P5546954788330190246

`A122645(2^(n+2))`
-/

namespace A122623.P5546954788330190246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122645 (2 ^ (n + 2))

end

end A122623.P5546954788330190246

/-!
# A122624: a(n) = n_{2^n}.

The programs for A122624, there is no canonical definition to state claims against.
-/

/-! ## A122624.P17323102410038551690

`A004905(A185255(3*n)+A122156(n+1)+1)`
-/

namespace A122624.P17323102410038551690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004905 (A185255 (3 * n) + A122156 (n + 1) + 1).toNat

end

end A122624.P17323102410038551690

/-! ## A122624.P4229026932989790116

`dr(lt[0, ∏{digits}[n, #]])^A110731(n+1)`
-/

namespace A122624.P4229026932989790116
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).prod

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) : ℚ) ^ (A110731 (n + 1) : ℤ)

end

end A122624.P4229026932989790116

/-! ## A122624.P11119387964194928120

`Δ[record[∑{digits}[n, #]^A351241(n+1)]]+n`
-/

namespace A122624.P11119387964194928120
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f3 n)).map fun (x : ℕ) => x).sum : ℕ) : ℚ) ^ (A351241 (n + 1) : ℤ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℚ)

end

end A122624.P11119387964194928120

/-!
# A122625: a(n) = n_{n^2}.

The programs for A122625, there is no canonical definition to state claims against.
-/

/-! ## A122625.P8355708046058836638

`2*A122627(n+1)-A122618(n+1)`
-/

namespace A122625.P8355708046058836638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A122627 (n + 1) - A122618 (n + 1)

end

end A122625.P8355708046058836638

/-! ## A122625.P16237959221834415438

`A010879(n+1)+(n+1)²*A054899(n+1)`
-/

namespace A122625.P16237959221834415438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (n + 1) + ((n + 1) ^ 2 : ℤ) * A054899 (n + 1)

end

end A122625.P16237959221834415438

/-! ## A122625.P4967365055553457692

`A010879(n+1)+(n+1)²*A059995(n+1)`
-/

namespace A122625.P4967365055553457692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (n + 1) + ((n + 1) ^ 2 : ℤ) * A059995 (n + 1)

end

end A122625.P4967365055553457692

/-! ## A122625.P3064214596422497891

`A005843(A122627(n+1))-A083292(n+1)`
-/

namespace A122625.P3064214596422497891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A122627 (n + 1)).toNat - A083292 (n + 1)

end

end A122625.P3064214596422497891

/-! ## A122625.P16333499036987961546

`A005843(A122627(n+1))-A122618(n+1)`
-/

namespace A122625.P16333499036987961546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A122627 (n + 1)).toNat - A122618 (n + 1)

end

end A122625.P16333499036987961546

/-! ## A122625.P2488501860438380308

`A122618(n+1)+A002378(n)*A102684(n)`
-/

namespace A122625.P2488501860438380308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 1) + A002378 n * A102684 n

end

end A122625.P2488501860438380308

/-! ## A122625.P16740800681499817171

`A122627(n+1)+A000217(n)*A061217(n+1)`
-/

namespace A122625.P16740800681499817171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122627 (n + 1) + A000217 n * A061217 (n + 1)

end

end A122625.P16740800681499817171

/-! ## A122625.P6620853467298294595

`A122618(n+1)+A002378(n)*A061217(n+1)`
-/

namespace A122625.P6620853467298294595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 1) + A002378 n * A061217 (n + 1)

end

end A122625.P6620853467298294595

/-!
# A122626: a(n) = {n^2}_{n^2}.

The programs for A122626, there is no canonical definition to state claims against.
-/

/-! ## A122626.P3172726084034400578

`A122618((1+n)²)`
-/

namespace A122626.P3172726084034400578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 ((1 + n) ^ 2)

end

end A122626.P3172726084034400578

/-! ## A122626.P2825092259527463566

`record[A122618(A065648(n)²)]`
-/

namespace A122626.P2825092259527463566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A065648 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P2825092259527463566

/-! ## A122626.P11367703997436924459

`record[A122618(A133310(n)²)]`
-/

namespace A122626.P11367703997436924459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A133310 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P11367703997436924459

/-! ## A122626.P16095003740956935647

`record[A122618(A141256(n)²)]`
-/

namespace A122626.P16095003740956935647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A141256 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P16095003740956935647

/-! ## A122626.P12692484452024540695

`record[A122618(A262519(n)²)]`
-/

namespace A122626.P12692484452024540695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A262519 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P12692484452024540695

/-! ## A122626.P14638583324424442772

`record[A122618(A286543(n)²)]`
-/

namespace A122626.P14638583324424442772
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A286543 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P14638583324424442772

/-! ## A122626.P6490695647162552165

`record[A122618(A286554(n)²)]`
-/

namespace A122626.P6490695647162552165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A286554 n ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P6490695647162552165

/-! ## A122626.P10838632366936701978

`record[A122618((A133265(n)/2)²)]`
-/

namespace A122626.P10838632366936701978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (SequenceMachineLib.roundAway (((A133265 n : ℚ) / 2) ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P10838632366936701978

/-! ## A122626.P14239290063757696643

`record[A122618(A028898(n+1)*A028898(n+1))]`
-/

namespace A122626.P14239290063757696643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A028898 (n + 1) * A028898 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122626.P14239290063757696643

/-!
# A122627: a(n) = n_t(n) where t() = triangular numbers A000217.

The programs for A122627, there is no canonical definition to state claims against.
-/

/-! ## A122627.P523800640453508626

`(A122625(n+1)+A122618(n+1))/2`
-/

namespace A122627.P523800640453508626
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122625 (n + 1) + A122618 (n + 1) : ℚ) / 2

end

end A122627.P523800640453508626

/-!
# A122628: a(n) = t(n)_t(n) where t() = triangular numbers A000217.

The programs for A122628, there is no canonical definition to state claims against.
-/

/-! ## A122628.P6474868981688738070

`A122618(∑[1+n])`
-/

namespace A122628.P6474868981688738070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122628.P6474868981688738070

/-! ## A122628.P4583191541146022310

`record[A122618(A038722(n+1))]`
-/

namespace A122628.P4583191541146022310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A038722 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P4583191541146022310

/-! ## A122628.P6760713027704879632

`record[A122618(A066182(n+1))]`
-/

namespace A122628.P6760713027704879632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A066182 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P6760713027704879632

/-! ## A122628.P239072840126011976

`record[A122618(A257506(n+1))]`
-/

namespace A122628.P239072840126011976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A257506 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P239072840126011976

/-! ## A122628.P1165009641197580492

`record[gcd(A025581(n), A122618(n+1))]`
-/

namespace A122628.P1165009641197580492
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A025581 n) (A122618 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P1165009641197580492

/-! ## A122628.P3078471315387798003

`record[(2-A130321(n))*A122618(n+1)]`
-/

namespace A122628.P3078471315387798003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A130321 n) * A122618 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P3078471315387798003

/-! ## A122628.P2421523347822554814

`record[A122618(A000217(A133310(n)))]`
-/

namespace A122628.P2421523347822554814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A000217 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P2421523347822554814

/-! ## A122628.P12010528536902587768

`record[A122618(A000217(A141256(n)))]`
-/

namespace A122628.P12010528536902587768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A000217 (A141256 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122628.P12010528536902587768

/-!
# A122629: n_F(n) where F() = Fibonacci numbers A000045.

The programs for A122629, there is no canonical definition to state claims against.
-/

/-! ## A122629.P16043150137007689694

`A010879(n+1)+A000045(n+1)*A059995(n+1)`
-/

namespace A122629.P16043150137007689694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010879 (n + 1) + A000045 (n + 1) * A059995 (n + 1)

end

end A122629.P16043150137007689694

/-! ## A122629.P7571866449128717068

`A102576(A256005(n+1))`
-/

namespace A122629.P7571866449128717068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102576 (A256005 (n + 1)).toNat

end

end A122629.P7571866449128717068

/-! ## A122629.P2196189340186545662

`eq[A065518(n+1), A123895(n)]`
-/

namespace A122629.P2196189340186545662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A122629.P2196189340186545662

/-! ## A122629.P3509142997842803768

`eq[A123895(n), A137424(n+1)]`
-/

namespace A122629.P3509142997842803768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123895 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137424 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A122629.P3509142997842803768

/-! ## A122629.P6722213354326423361

`∩[A102576(n+1), A385298(n+1)]`
-/

namespace A122629.P6722213354326423361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102576 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385298 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A122629.P6722213354326423361

/-!
# A122632: Table T(n,k) = number of initial segments of Beatty sequences for numbers > 1 of length k, cutting sequence so that all terms are < n.

The programs for A122632, there is no canonical definition to state claims against.
-/

/-! ## A122632.P15669058591201628162

`A043531(A146959(n))`
-/

namespace A122632.P15669058591201628162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043531 (A146959 n).toNat

end

end A122632.P15669058591201628162

/-! ## A122632.P8426626242140686669

`ceil(A001222(5-A176226(n))/2)`
-/

namespace A122632.P8426626242140686669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A001222 (5 - A176226 n).toNat : ℚ) / 2⌉

end

end A122632.P8426626242140686669

/-! ## A122632.P11399312628003248658

`A065033(A001222(5-A176226(n)))`
-/

namespace A122632.P11399312628003248658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A001222 (5 - A176226 n).toNat).toNat

end

end A122632.P11399312628003248658

/-! ## A122632.P7573561273242215110

`A374741(A038871(n+2))`
-/

namespace A122632.P7573561273242215110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374741 (A038871 (n + 2)).toNat

end

end A122632.P7573561273242215110

/-! ## A122632.P2081685445891102379

`A227349(A155495(n))`
-/

namespace A122632.P2081685445891102379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227349 (A155495 n).toNat

end

end A122632.P2081685445891102379

/-!
# A122633: F(n)_n where F() = Fibonacci numbers A000045.

The programs for A122633, there is no canonical definition to state claims against.
-/

/-! ## A122633.P4277099367728842480

`A070082(A152806(n))`
-/

namespace A122633.P4277099367728842480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070082 (A152806 n).toNat

end

end A122633.P4277099367728842480

/-! ## A122633.P11058423725139443460

`row(∑[A250207(A052529(n))])`
-/

namespace A122633.P11058423725139443460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250207 (A052529 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A122633.P11058423725139443460

/-! ## A122633.P12079661415318628247

`eq[36, lcm(36, n)]-A000045(A307148(n))`
-/

namespace A122633.P12079661415318628247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  36

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 36 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - A000045 (A307148 n).toNat

end

end A122633.P12079661415318628247

/-! ## A122633.P7414535454476792660

`A005854(3*n+7)+val(A004067(n+7), 6)`
-/

namespace A122633.P7414535454476792660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005854 (3 * n + 7) + (SequenceMachineLib.valuation (A004067 (n + 7)).toNat 6 : ℤ)

end

end A122633.P7414535454476792660

/-! ## A122633.P2514640581700718207

`A303656(A034851(n)+A005651(n))`
-/

namespace A122633.P2514640581700718207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303656 (A034851 n + A005651 n).toNat

end

end A122633.P2514640581700718207

/-!
# A122638: a(n) = {n+1}_n.

The programs for A122638, there is no canonical definition to state claims against.
-/

/-! ## A122638.P7034200759803665655

`A083291(A034856(2+n))`
-/

namespace A122638.P7034200759803665655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083291 (A034856 (2 + n)).toNat

end

end A122638.P7034200759803665655

/-! ## A122638.P5166293783497135604

`A083292(n+2)-A102684(n+1)`
-/

namespace A122638.P5166293783497135604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 (n + 2) - A102684 (n + 1)

end

end A122638.P5166293783497135604

/-! ## A122638.P4075896663142189005

`A122618(n+2)-A102684(n+1)`
-/

namespace A122638.P4075896663142189005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 2) - A102684 (n + 1)

end

end A122638.P4075896663142189005

/-! ## A122638.P15796146038471898629

`A083292(n+2)-A054899(n+2)`
-/

namespace A122638.P15796146038471898629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 (n + 2) - A054899 (n + 2)

end

end A122638.P15796146038471898629

/-! ## A122638.P6947779995875899449

`A083292(n+2)-A059995(n+2)`
-/

namespace A122638.P6947779995875899449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 (n + 2) - A059995 (n + 2)

end

end A122638.P6947779995875899449

/-! ## A122638.P5139030492831736005

`A083292(n+2)-A061217(n+2)`
-/

namespace A122638.P5139030492831736005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083292 (n + 2) - A061217 (n + 2)

end

end A122638.P5139030492831736005

/-! ## A122638.P479838240278258331

`A122618(n+2)-A054899(n+2)`
-/

namespace A122638.P479838240278258331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 2) - A054899 (n + 2)

end

end A122638.P479838240278258331

/-! ## A122638.P14450394214539822738

`A122618(n+2)-A061217(n+2)`
-/

namespace A122638.P14450394214539822738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 2) - A061217 (n + 2)

end

end A122638.P14450394214539822738

/-! ## A122638.P17644679146209602610

`A122618(n+2)+A122618(n+2)-A122620(n+2)`
-/

namespace A122638.P17644679146209602610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 2) + A122618 (n + 2) - A122620 (n + 2)

end

end A122638.P17644679146209602610

/-!
# A122639: n_{2n+1}.

The programs for A122639, there is no canonical definition to state claims against.
-/

/-! ## A122639.P12040076278949427284

`n-(9-A005843(n))*floor(n/10)`
-/

namespace A122639.P12040076278949427284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (9 - A005843 n) * ⌊(n : ℚ) / 10⌋

end

end A122639.P12040076278949427284

/-! ## A122639.P5589803558617034199

`(2*(n-5)+1)*A059995(n)+n`
-/

namespace A122639.P5589803558617034199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * ((n : ℤ) - 5) + 1) * A059995 n + (n : ℤ)

end

end A122639.P5589803558617034199

/-! ## A122639.P16865582566652977315

`A007953(n)+A004277(n)*A054899(n)`
-/

namespace A122639.P16865582566652977315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n + A004277 n * A054899 n

end

end A122639.P16865582566652977315

/-! ## A122639.P1004338779519657321

`(∑{digits}[n, #]+n)%A123311(n-∑{digits}[n, #])+n`
-/

namespace A122639.P1004338779519657321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum + n : ℕ) : ℤ) (A123311 (n - ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum)) + (n : ℤ)

end

end A122639.P1004338779519657321

/-!
# A122640: a(n) = {2n}_n.

The programs for A122640, there is no canonical definition to state claims against.
-/

/-! ## A122640.P3112814049505230838

`A122641(1+n)-1`
-/

namespace A122640.P3112814049505230838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122641 (1 + n) - 1

end

end A122640.P3112814049505230838

/-! ## A122640.P9610432638427540385

`A023443(A122641(1+n))`
-/

namespace A122640.P9610432638427540385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A122641 (1 + n)).toNat

end

end A122640.P9610432638427540385

/-! ## A122640.P11102710238989204630

`A233583(A122641(n+1))`
-/

namespace A122640.P11102710238989204630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A122641 (n + 1)).toNat

end

end A122640.P11102710238989204630

/-!
# A122641: {2n+1}_n.

The programs for A122641, there is no canonical definition to state claims against.
-/

/-! ## A122641.P1836303116721952046

`1+A122640(n+1)`
-/

namespace A122641.P1836303116721952046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A122640 (n + 1)

end

end A122641.P1836303116721952046

/-! ## A122641.P11937467986855936492

`-xor(A122640(-xor(n, -1)), -1)`
-/

namespace A122641.P11937467986855936492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (A122640 (-Int.xor (n : ℤ) (-1)).toNat) (-1)

end

end A122641.P11937467986855936492

/-! ## A122641.P2407956334827708985

`A020725(A122640(1+n))`
-/

namespace A122641.P2407956334827708985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A122640 (1 + n)).toNat

end

end A122641.P2407956334827708985

/-! ## A122641.P5705858223913535567

`A131209(A122640(n+1))`
-/

namespace A122641.P5705858223913535567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131209 (A122640 (n + 1)).toNat

end

end A122641.P5705858223913535567

/-!
# A122642: {2n}_{2n}.

The programs for A122642, there is no canonical definition to state claims against.
-/

/-! ## A122642.P5917753317330709523

`A122618(2*(1+n))`
-/

namespace A122642.P5917753317330709523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (2 * (1 + n))

end

end A122642.P5917753317330709523

/-! ## A122642.P12158654810263156114

`record[A122618(abs(xor(n, -2)))]`
-/

namespace A122642.P12158654810263156114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 |Int.xor (n : ℤ) (-2)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P12158654810263156114

/-! ## A122642.P42684439634870716

`record[A122618(xor(1, n)+1)]`
-/

namespace A122642.P42684439634870716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P42684439634870716

/-! ## A122642.P12197038808684304363

`record[A122618(n^(n%2)+1)]`
-/

namespace A122642.P12197038808684304363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n ^ (n % 2) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P12197038808684304363

/-! ## A122642.P7446651441792665580

`record[A122618(n+2)/gcd(2, n+1)]`
-/

namespace A122642.P7446651441792665580
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122618 (n + 2) : ℚ) / (Nat.gcd 2 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P7446651441792665580

/-! ## A122642.P4693114903192529271

`record[A122618(A133265(n))]`
-/

namespace A122642.P4693114903192529271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A133265 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P4693114903192529271

/-! ## A122642.P13461407843742965930

`record[A122618(A004442(n)+1)]`
-/

namespace A122642.P13461407843742965930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A004442 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P13461407843742965930

/-! ## A122642.P17095895965022274591

`record[A122618(2*A065648(n))]`
-/

namespace A122642.P17095895965022274591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (2 * A065648 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P17095895965022274591

/-! ## A122642.P3529728006886516840

`record[A122618(2*A133310(n))]`
-/

namespace A122642.P3529728006886516840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (2 * A133310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122642.P3529728006886516840

/-!
# A122643: {2n+1}_{2n+1}.

The programs for A122643, there is no canonical definition to state claims against.
-/

/-! ## A122643.P2633781896801903618

`A122618(Δ[n²])`
-/

namespace A122643.P2633781896801903618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A122643.P2633781896801903618

/-! ## A122643.P16211155187662210794

`record[A122618(n^(n%2))]`
-/

namespace A122643.P16211155187662210794
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n ^ (n % 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122643.P16211155187662210794

/-! ## A122643.P12393874969199857836

`record[A122618(lcm(2, n+1)/2)]`
-/

namespace A122643.P12393874969199857836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (SequenceMachineLib.roundAway ((Nat.lcm 2 (n + 1) : ℚ) / 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122643.P12393874969199857836

/-! ## A122643.P11234153949300358685

`record[A122618(n+2)^and(1, n)]`
-/

namespace A122643.P11234153949300358685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (n + 2) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122643.P11234153949300358685

/-! ## A122643.P17489555901319599097

`record[(-1)^n*A122618(n+1)]`
-/

namespace A122643.P17489555901319599097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A122618 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122643.P17489555901319599097

/-! ## A122643.P7930573419956912136

`record[A122618(A133265(n)-1)]`
-/

namespace A122643.P7930573419956912136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A133265 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122643.P7930573419956912136

/-!
# A122644: n_phi(n) where phi() = A000010.

The programs for A122644, there is no canonical definition to state claims against.
-/

/-! ## A122644.P10392326786064191279

`A083291(∑[n+1]+A000010(n+1))`
-/

namespace A122644.P10392326786064191279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083291 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A000010 (n + 1)).toNat

end

end A122644.P10392326786064191279

/-!
# A122645: a(n) = phi(n)_phi(n) where phi() = A000010.

The programs for A122645, there is no canonical definition to state claims against.
-/

/-! ## A122645.P11658271331036607005

`A122618(A000010(n+1))`
-/

namespace A122645.P11658271331036607005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A000010 (n + 1)).toNat

end

end A122645.P11658271331036607005

/-! ## A122645.P1180420102385566451

`A122618(Δ[A002088(n)])`
-/

namespace A122645.P1180420102385566451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (f1 (n + 1) - f1 n).toNat

end

end A122645.P1180420102385566451

/-! ## A122645.P6052039145102471619

`A122618(n-∑{#}[n, 1-floor(1/gcd(n+1, #))]+1)`
-/

namespace A122645.P6052039145102471619
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 ((n : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (1 - ⌊1 / (Nat.gcd (n + 1) k : ℚ)⌋) + 1).toNat

end

end A122645.P6052039145102471619

/-!
# A122646: phi(n)_n where phi() = A000010.

The programs for A122646, there is no canonical definition to state claims against.
-/

/-! ## A122646.P4016892540277956145

`A058183(((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])%A076907(n+1))`
-/

namespace A122646.P4016892540277956145
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058183 (Int.tmod (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))) (A076907 (n + 1))).toNat

end

end A122646.P4016892540277956145

/-! ## A122646.P18083513546113796384

`A225580((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])%A073350(2*n+1)`
-/

namespace A122646.P18083513546113796384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A225580 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat) (A073350 (2 * n + 1))

end

end A122646.P18083513546113796384

/-! ## A122646.P16643670998932387392

`A058183((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])%A018936(2*(n+2))`
-/

namespace A122646.P16643670998932387392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058183 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))).toNat) (A018936 (2 * (n + 2)))

end

end A122646.P16643670998932387392

/-! ## A122646.P17175254580381554055

`A225580(Δ[A002088(n)])%A094144(n+1)`
-/

namespace A122646.P17175254580381554055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A225580 (f1 (n + 1) - f1 n).toNat) (A094144 (n + 1))

end

end A122646.P17175254580381554055

/-!
# A122647: Number of permutations of length 2*n-1 with no local maxima or minima in even positions.

The programs for A122647, there is no canonical definition to state claims against.
-/

/-! ## A122647.P4883681917284190126

`A113583(n+1)/2^n`
-/

namespace A122647.P4883681917284190126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A113583 (n + 1) : ℚ) / (2 ^ n : ℚ)

end

end A122647.P4883681917284190126

/-! ## A122647.P15152525942469849561

`A261683(n+1)/(2*(n+1))`
-/

namespace A122647.P15152525942469849561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261683 (n + 1) : ℚ) / (2 * (n + 1) : ℚ)

end

end A122647.P15152525942469849561

/-!
# A122648: Expansion of e.g.f.: exp(x^2)*(exp(2*x)+1)/2.

The programs for A122648, there is no canonical definition to state claims against.
-/

/-! ## A122648.P12007576575903451350

`A089221(A052393(n))`
-/

namespace A122648.P12007576575903451350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089221 (A052393 n).toNat

end

end A122648.P12007576575903451350

/-! ## A122648.P7821796471897222236

`A127240(A063782(n))-1`
-/

namespace A122648.P7821796471897222236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127240 (A063782 n).toNat - 1

end

end A122648.P7821796471897222236

/-!
# A122649: Difference between the double factorial of the n-th nonnegative odd number and the double factorial of the n-th nonnegative even number.

The programs for A122649, the canonical program `A122649.P2036688107088839634` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122649 has offset 1).

The definition of A122649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122649.P2036688107088839634

`(4*(n+1)-5)*a(n-1)-(2*(n+1)-4)*(2*(n+1)-3)*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122649

/-- `(4*(n+1)-5)*a(n-1)-(2*(n+1)-4)*(2*(n+1)-3)*a(n-2)` -/
def P2036688107088839634.Spec : Prop :=
  ∀ n, P2036688107088839634.a n = A122649 (n + 1)

theorem P2036688107088839634.correct : P2036688107088839634.Spec := by
  intro n
  simp only [A122649, Nat.add_sub_cancel]

end A122649

/-! ## A122649.P4725252953293493387

`A006882(2*(n+1)-1)-A000165(n)`
-/

namespace A122649.P4725252953293493387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006882 (2 * (n + 1) - 1) - A000165 n

end

end A122649.P4725252953293493387

namespace A122649

/-- `A006882(2*(n+1)-1)-A000165(n)` -/
def P4725252953293493387.Spec : Prop :=
  ∀ n, P4725252953293493387.a n = A122649 (n + 1)

end A122649

/-! ## A122649.P9117839249956703158

`∏[Δ[n²]]-2^n*n!`
-/

namespace A122649.P9117839249956703158
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - (2 ^ n * Nat.factorial n : ℤ)

end

end A122649.P9117839249956703158

namespace A122649

/-- `∏[Δ[n²]]-2^n*n!` -/
def P9117839249956703158.Spec : Prop :=
  ∀ n, P9117839249956703158.a n = A122649 (n + 1)

end A122649

/-! ## A122649.P10176903657117933655

`abs(∏[2*n+1]-2^n*n!)`
-/

namespace A122649.P10176903657117933655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (2 ^ n * Nat.factorial n : ℤ)|

end

end A122649.P10176903657117933655

namespace A122649

/-- `abs(∏[2*n+1]-2^n*n!)` -/
def P10176903657117933655.Spec : Prop :=
  ∀ n, P10176903657117933655.a n = A122649 (n + 1)

end A122649

/-! ## A122649.P8788390578985740250

`∏[a(n-1)+2]-n!/2^-n` with `a(0)=1`
-/

namespace A122649.P8788390578985740250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - (Nat.factorial n : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A122649.P8788390578985740250

namespace A122649

/-- `∏[a(n-1)+2]-n!/2^-n` -/
def P8788390578985740250.Spec : Prop :=
  ∀ n, P8788390578985740250.a n = (A122649 (n + 1) : ℚ)

end A122649

/-! ## A122649.P3609654532124498192

`∏[a(n-1)+2]-2^(log2(n!)+n)` with `a(0)=1`
-/

namespace A122649.P3609654532124498192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) - (2 : ℝ) ^ (Real.logb 2 (Nat.factorial n : ℝ) + (n : ℝ))

end

end A122649.P3609654532124498192

namespace A122649

/-- `∏[a(n-1)+2]-2^(log2(n!)+n)` -/
def P3609654532124498192.Spec : Prop :=
  ∀ n, P3609654532124498192.a n = (A122649 (n + 1) : ℝ)

end A122649

/-! ## A122649.P14115837237707430971

`abs(∏[a(n-1)-2])-n!/2^-n` with `a(0)=-1`
-/

namespace A122649.P14115837237707430971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  f1 (n - 1) - 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((|∏ j ∈ Finset.range (n + 1), f1 j| : ℤ) : ℚ) - (Nat.factorial n : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A122649.P14115837237707430971

namespace A122649

/-- `abs(∏[a(n-1)-2])-n!/2^-n` -/
def P14115837237707430971.Spec : Prop :=
  ∀ n, P14115837237707430971.a n = (A122649 (n + 1) : ℚ)

end A122649

/-! ## A122649.P6341055454658892456

`∏[Δ[n²]]-A000165(n)`
-/

namespace A122649.P6341055454658892456
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j - A000165 n

end

end A122649.P6341055454658892456

namespace A122649

/-- `∏[Δ[n²]]-A000165(n)` -/
def P6341055454658892456.Spec : Prop :=
  ∀ n, P6341055454658892456.a n = A122649 (n + 1)

end A122649

/-! ## A122649.P1494553643185518642

`A001147(n+1)-n!*2^n`
-/

namespace A122649.P1494553643185518642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 (n + 1) - (Nat.factorial n * 2 ^ n : ℤ)

end

end A122649.P1494553643185518642

namespace A122649

/-- `A001147(n+1)-n!*2^n` -/
def P1494553643185518642.Spec : Prop :=
  ∀ n, P1494553643185518642.a n = A122649 (n + 1)

end A122649

/-! ## A122649.P5414928901113676953

`∏[2*n+1]-∏[A028310(2*n)]`
-/

namespace A122649.P5414928901113676953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∏ j ∈ Finset.range (n + 1), f2 j

end

end A122649.P5414928901113676953

namespace A122649

/-- `∏[2*n+1]-∏[A028310(2*n)]` -/
def P5414928901113676953.Spec : Prop :=
  ∀ n, P5414928901113676953.a n = A122649 (n + 1)

end A122649

/-!
# A122650: Fibonacci numbers starting at F(23).

The programs for A122650, the canonical program `A122650.P15911976050261522756` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122650 has offset 1).

The definition of A122650 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122650.P15911976050261522756

`A000045(n+23)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122650

/-- `A000045(n+23)` -/
def P15911976050261522756.Spec : Prop :=
  ∀ n, P15911976050261522756.a n = A122650 (n + 1)

theorem P15911976050261522756.correct : P15911976050261522756.Spec := by
  intro n
  simp only [A122650, Nat.add_sub_cancel]

end A122650

/-! ## A122650.P15600736032436235542

`A020701(n+19)`
-/

namespace A122650.P15600736032436235542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 (n + 19)

end

end A122650.P15600736032436235542

namespace A122650

/-- `A020701(n+19)` -/
def P15600736032436235542.Spec : Prop :=
  ∀ n, P15600736032436235542.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P10569664394400890175

`A020695(n+20)`
-/

namespace A122650.P10569664394400890175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (n + 20)

end

end A122650.P10569664394400890175

namespace A122650

/-- `A020695(n+20)` -/
def P10569664394400890175.Spec : Prop :=
  ∀ n, P10569664394400890175.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P2769643513978397504

`A212804(24+n)`
-/

namespace A122650.P2769643513978397504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (24 + n)

end

end A122650.P2769643513978397504

namespace A122650

/-- `A212804(24+n)` -/
def P2769643513978397504.Spec : Prop :=
  ∀ n, P2769643513978397504.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P8170011831345518498

`A324969(n+24)`
-/

namespace A122650.P8170011831345518498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (n + 24)

end

end A122650.P8170011831345518498

namespace A122650

/-- `A324969(n+24)` -/
def P8170011831345518498.Spec : Prop :=
  ∀ n, P8170011831345518498.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P8370511967183568166

`A000071(n+23)+1`
-/

namespace A122650.P8370511967183568166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 23) + 1

end

end A122650.P8370511967183568166

namespace A122650

/-- `A000071(n+23)+1` -/
def P8370511967183568166.Spec : Prop :=
  ∀ n, P8370511967183568166.a n = A122650 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8370511967183568166.correct : P8370511967183568166.Spec := by
  intro n
  simp only [A122650, Nat.add_sub_cancel, A122650.P8370511967183568166.a, A122650.P15911976050261522756.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A122650

/-! ## A122650.P6424444333284465330

`A020712(3*(n/3+6))`
-/

namespace A122650.P6424444333284465330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020712 (SequenceMachineLib.roundAway (3 * ((n : ℚ) / 3 + 6))).toNat

end

end A122650.P6424444333284465330

namespace A122650

/-- `A020712(3*(n/3+6))` -/
def P6424444333284465330.Spec : Prop :=
  ∀ n, P6424444333284465330.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P6357103536372529352

`A001611(A000027(n+1)+22)-1`
-/

namespace A122650.P6357103536372529352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (A000027 (n + 1) + 22).toNat - 1

end

end A122650.P6357103536372529352

namespace A122650

/-- `A001611(A000027(n+1)+22)-1` -/
def P6357103536372529352.Spec : Prop :=
  ∀ n, P6357103536372529352.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P15176002337817317731

`Δ[A020706(n+20)]`
-/

namespace A122650.P15176002337817317731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020706 (n + 20)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122650.P15176002337817317731

namespace A122650

/-- `Δ[A020706(n+20)]` -/
def P15176002337817317731.Spec : Prop :=
  ∀ n, P15176002337817317731.a n = A122650 (n + 1)

end A122650

/-! ## A122650.P1965623373367240830

`Δ[A000071(n+24)]`
-/

namespace A122650.P1965623373367240830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 24)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122650.P1965623373367240830

namespace A122650

/-- `Δ[A000071(n+24)]` -/
def P1965623373367240830.Spec : Prop :=
  ∀ n, P1965623373367240830.a n = A122650 (n + 1)

end A122650

/-!
# A122651: Number of partitions of n into distinct parts, with each part divisible by the next.

The programs for A122651, there is no canonical definition to state claims against.
-/

/-! ## A122651.P15026888969584847703

`A167865(abs(1-n))+A167865(n)`
-/

namespace A122651.P15026888969584847703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167865 |1 - (n : ℤ)|.toNat + A167865 n

end

end A122651.P15026888969584847703

/-! ## A122651.P16214337724558700781

`A160385(or(n+1, A078843(n)))`
-/

namespace A122651.P16214337724558700781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160385 (Int.lor (n + 1 : ℤ) (A078843 n)).toNat

end

end A122651.P16214337724558700781

/-! ## A122651.P6525370304638485522

`A343378(A077342(n+1)-A011655(n))`
-/

namespace A122651.P6525370304638485522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343378 (A077342 (n + 1) - A011655 n).toNat

end

end A122651.P6525370304638485522

/-!
# A122652: a(0) = 0, a(1) = 4; for n > 1, a(n) = 10*a(n-1) - a(n-2).

The programs for A122652, the canonical program `A122652.P586422497315091442` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122652 has offset 0).

The definition of A122652 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)-a(n-2)` (program `A122652.P586422497315091442`, by `A122652.P586422497315091442.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122652.P14362858319844815227

`ogf(4x/(1-10x+x^2))`
-/

namespace A122652.P14362858319844815227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4] [1, -10, 1] n

end

end A122652.P14362858319844815227

namespace A122652

/-- `ogf(4x/(1-10x+x^2))` -/
def P14362858319844815227.Spec : Prop :=
  ∀ n, P14362858319844815227.a n = A122652 n

/-- Found by the tactic `generating_function`. -/
theorem P14362858319844815227.correct : P14362858319844815227.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122652, Nat.add_sub_cancel, A122652.P14362858319844815227.a, A122652.P586422497315091442.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122652

/-! ## A122652.P586422497315091442

`10*a(n-1)-a(n-2)` with `a(0)=0, a(1)=4`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122652

/-- `10*a(n-1)-a(n-2)` -/
def P586422497315091442.Spec : Prop :=
  ∀ n, P586422497315091442.a n = A122652 n

theorem P586422497315091442.correct : P586422497315091442.Spec := by
  intro n
  simp only [A122652]

end A122652

/-! ## A122652.P6352225494912335864

`2*A001078(n)`
-/

namespace A122652.P6352225494912335864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001078 n

end

end A122652.P6352225494912335864

namespace A122652

/-- `2*A001078(n)` -/
def P6352225494912335864.Spec : Prop :=
  ∀ n, P6352225494912335864.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6352225494912335864.correct : P6352225494912335864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P6352225494912335864.a, A122652.P586422497315091442.a] [A001078, A001078.P5768478573712416427.a]

end A122652

/-! ## A122652.P7427747468589034061

`4*A004189(n)`
-/

namespace A122652.P7427747468589034061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A004189 n

end

end A122652.P7427747468589034061

namespace A122652

/-- `4*A004189(n)` -/
def P7427747468589034061.Spec : Prop :=
  ∀ n, P7427747468589034061.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7427747468589034061.correct : P7427747468589034061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P7427747468589034061.a, A122652.P586422497315091442.a] [A004189, A004189.P15540389601031025057.a]

end A122652

/-! ## A122652.P13866984396927169088

`floor(A004291(n)/3)`
-/

namespace A122652.P13866984396927169088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004291 n : ℚ) / 3⌋

end

end A122652.P13866984396927169088

namespace A122652

/-- `floor(A004291(n)/3)` -/
def P13866984396927169088.Spec : Prop :=
  ∀ n, P13866984396927169088.a n = A122652 n

end A122652

/-! ## A122652.P16055031678406066426

`Δ[A072256(n)/2]`
-/

namespace A122652.P16055031678406066426
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A072256 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122652.P16055031678406066426

namespace A122652

/-- `Δ[A072256(n)/2]` -/
def P16055031678406066426.Spec : Prop :=
  ∀ n, P16055031678406066426.a n = (A122652 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16055031678406066426.correct : P16055031678406066426.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P16055031678406066426.f1, A122652.P16055031678406066426.a, A122652.P586422497315091442.a] [A072256, A072256.P9120941789255463504.a]

end A122652

/-! ## A122652.P25503969072129907

`A204519(3*(n+1))`
-/

namespace A122652.P25503969072129907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204519 (3 * (n + 1))

end

end A122652.P25503969072129907

namespace A122652

/-- `A204519(3*(n+1))` -/
def P25503969072129907.Spec : Prop :=
  ∀ n, P25503969072129907.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P25503969072129907.correct : P25503969072129907.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P25503969072129907.a, A122652.P586422497315091442.a] [A204519, A204519.P4349383431821657763.a]

end A122652

/-! ## A122652.P16948136675170792527

`2/3*A122653(n)`
-/

namespace A122652.P16948136675170792527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) / 3 * (A122653 n : ℚ)

end

end A122652.P16948136675170792527

namespace A122652

/-- `2/3*A122653(n)` -/
def P16948136675170792527.Spec : Prop :=
  ∀ n, P16948136675170792527.a n = (A122652 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16948136675170792527.correct : P16948136675170792527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P16948136675170792527.a, A122652.P586422497315091442.a] [A122653, A122653.P2879239991648145167.a]

end A122652

/-! ## A122652.P12586739993025151719

`A001079(n)-A072256(n)`
-/

namespace A122652.P12586739993025151719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001079 n - A072256 n

end

end A122652.P12586739993025151719

namespace A122652

/-- `A001079(n)-A072256(n)` -/
def P12586739993025151719.Spec : Prop :=
  ∀ n, P12586739993025151719.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12586739993025151719.correct : P12586739993025151719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P12586739993025151719.a, A122652.P586422497315091442.a] [A001079, A001079.P5709941662240548588.a, A072256, A072256.P9120941789255463504.a]

end A122652

/-! ## A122652.P11798981714951450175

`A122653(n)-A001078(n)`
-/

namespace A122652.P11798981714951450175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122653 n - A001078 n

end

end A122652.P11798981714951450175

namespace A122652

/-- `A122653(n)-A001078(n)` -/
def P11798981714951450175.Spec : Prop :=
  ∀ n, P11798981714951450175.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11798981714951450175.correct : P11798981714951450175.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P11798981714951450175.a, A122652.P586422497315091442.a] [A001078, A001078.P5768478573712416427.a, A122653, A122653.P2879239991648145167.a]

end A122652

/-! ## A122652.P3119384657586246113

`A138288(n)-A001079(n)`
-/

namespace A122652.P3119384657586246113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138288 n - A001079 n

end

end A122652.P3119384657586246113

namespace A122652

/-- `A138288(n)-A001079(n)` -/
def P3119384657586246113.Spec : Prop :=
  ∀ n, P3119384657586246113.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3119384657586246113.correct : P3119384657586246113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P3119384657586246113.a, A122652.P586422497315091442.a] [A001079, A001079.P5709941662240548588.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A122652

/-! ## A122652.P5377101711580016281

`Δ[A004189(n)]-A001079(n)`
-/

namespace A122652.P5377101711580016281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004189 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001079 n

end

end A122652.P5377101711580016281

namespace A122652

/-- `Δ[A004189(n)]-A001079(n)` -/
def P5377101711580016281.Spec : Prop :=
  ∀ n, P5377101711580016281.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5377101711580016281.correct : P5377101711580016281.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P5377101711580016281.f1, A122652.P5377101711580016281.a, A122652.P586422497315091442.a] [A001079, A001079.P5709941662240548588.a, A004189, A004189.P15540389601031025057.a]

end A122652

/-! ## A122652.P1285639711898830741

`A041007(2*n)-A001079(n)`
-/

namespace A122652.P1285639711898830741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041007 (2 * n) - A001079 n

end

end A122652.P1285639711898830741

namespace A122652

/-- `A041007(2*n)-A001079(n)` -/
def P1285639711898830741.Spec : Prop :=
  ∀ n, P1285639711898830741.a n = A122652 n

end A122652

/-! ## A122652.P7999599243863831271

`A041039(2*n)-A001079(n)`
-/

namespace A122652.P7999599243863831271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041039 (2 * n) - A001079 n

end

end A122652.P7999599243863831271

namespace A122652

/-- `A041039(2*n)-A001079(n)` -/
def P7999599243863831271.Spec : Prop :=
  ∀ n, P7999599243863831271.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7999599243863831271.correct : P7999599243863831271.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P7999599243863831271.a, A122652.P586422497315091442.a] [A001079, A001079.P5709941662240548588.a, A041039, A041039.P11242654876068723159.a]

end A122652

/-! ## A122652.P8320193649437699760

`A004189(n)+A122653(n)/2`
-/

namespace A122652.P8320193649437699760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004189 n : ℚ) + (A122653 n : ℚ) / 2

end

end A122652.P8320193649437699760

namespace A122652

/-- `A004189(n)+A122653(n)/2` -/
def P8320193649437699760.Spec : Prop :=
  ∀ n, P8320193649437699760.a n = (A122652 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8320193649437699760.correct : P8320193649437699760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P8320193649437699760.a, A122652.P586422497315091442.a] [A004189, A004189.P15540389601031025057.a, A122653, A122653.P2879239991648145167.a]

end A122652

/-! ## A122652.P16724394087333861756

`2*(A001079(n)-A140780(n))`
-/

namespace A122652.P16724394087333861756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A001079 n - A140780 n)

end

end A122652.P16724394087333861756

namespace A122652

/-- `2*(A001079(n)-A140780(n))` -/
def P16724394087333861756.Spec : Prop :=
  ∀ n, P16724394087333861756.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16724394087333861756.correct : P16724394087333861756.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P16724394087333861756.a, A122652.P586422497315091442.a] [A001079, A001079.P5709941662240548588.a, A140780, A140780.P2272194548690573452.a]

end A122652

/-! ## A122652.P17799204090608449662

`A142239(2*n)-A001079(n)`
-/

namespace A122652.P17799204090608449662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142239 (2 * n) - A001079 n

end

end A122652.P17799204090608449662

namespace A122652

/-- `A142239(2*n)-A001079(n)` -/
def P17799204090608449662.Spec : Prop :=
  ∀ n, P17799204090608449662.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17799204090608449662.correct : P17799204090608449662.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P17799204090608449662.a, A122652.P586422497315091442.a] [A001079, A001079.P5709941662240548588.a, A142239, A142239.P13774150768703777367.a]

end A122652

/-! ## A122652.P7157454287908753524

`A080872(2*n)-A072256(n)`
-/

namespace A122652.P7157454287908753524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080872 (2 * n) - A072256 n

end

end A122652.P7157454287908753524

namespace A122652

/-- `A080872(2*n)-A072256(n)` -/
def P7157454287908753524.Spec : Prop :=
  ∀ n, P7157454287908753524.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7157454287908753524.correct : P7157454287908753524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P7157454287908753524.a, A122652.P586422497315091442.a] [A072256, A072256.P9120941789255463504.a, A080872, A080872.P4709834132088589509.a]

end A122652

/-! ## A122652.P17804636171987032890

`A077291(2*n)-A105038(n)`
-/

namespace A122652.P17804636171987032890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077291 (2 * n) - A105038 n

end

end A122652.P17804636171987032890

namespace A122652

/-- `A077291(2*n)-A105038(n)` -/
def P17804636171987032890.Spec : Prop :=
  ∀ n, P17804636171987032890.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17804636171987032890.correct : P17804636171987032890.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P17804636171987032890.a, A122652.P586422497315091442.a] [A077291, A077291.P18405443492975437405.a, A105038, A105038.P11189707905644348297.a]

end A122652

/-! ## A122652.P9265311997702833370

`2*(A054320(n)-A138288(n))`
-/

namespace A122652.P9265311997702833370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A054320 n - A138288 n)

end

end A122652.P9265311997702833370

namespace A122652

/-- `2*(A054320(n)-A138288(n))` -/
def P9265311997702833370.Spec : Prop :=
  ∀ n, P9265311997702833370.a n = A122652 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9265311997702833370.correct : P9265311997702833370.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122652] [A122652.P9265311997702833370.a, A122652.P586422497315091442.a] [A054320, A054320.P13654860824355659797.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a]

end A122652

/-!
# A122653: a(n) = 10*a(n-1) - a(n-2) with a(0)=0, a(1)=6.

The programs for A122653, the canonical program `A122653.P2879239991648145167` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122653 has offset 0).

The definition of A122653 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)-a(n-2)` (program `A122653.P2879239991648145167`, by `A122653.P2879239991648145167.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122653.P10339468123538218340

`ogf(6x/(1-10x+x^2))`
-/

namespace A122653.P10339468123538218340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6] [1, -10, 1] n

end

end A122653.P10339468123538218340

namespace A122653

/-- `ogf(6x/(1-10x+x^2))` -/
def P10339468123538218340.Spec : Prop :=
  ∀ n, P10339468123538218340.a n = A122653 n

/-- Found by the tactic `generating_function`. -/
theorem P10339468123538218340.correct : P10339468123538218340.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122653, Nat.add_sub_cancel, A122653.P10339468123538218340.a, A122653.P2879239991648145167.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122653

/-! ## A122653.P2879239991648145167

`10*a(n-1)-a(n-2)` with `a(0)=0, a(1)=6`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122653

/-- `10*a(n-1)-a(n-2)` -/
def P2879239991648145167.Spec : Prop :=
  ∀ n, P2879239991648145167.a n = A122653 n

theorem P2879239991648145167.correct : P2879239991648145167.Spec := by
  intro n
  simp only [A122653]

end A122653

/-! ## A122653.P13354987068962470231

`6*A004189(n)`
-/

namespace A122653.P13354987068962470231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A004189 n

end

end A122653.P13354987068962470231

namespace A122653

/-- `6*A004189(n)` -/
def P13354987068962470231.Spec : Prop :=
  ∀ n, P13354987068962470231.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13354987068962470231.correct : P13354987068962470231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P13354987068962470231.a, A122653.P2879239991648145167.a] [A004189, A004189.P15540389601031025057.a]

end A122653

/-! ## A122653.P9027307038178339667

`3*A001078(n)`
-/

namespace A122653.P9027307038178339667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A001078 n

end

end A122653.P9027307038178339667

namespace A122653

/-- `3*A001078(n)` -/
def P9027307038178339667.Spec : Prop :=
  ∀ n, P9027307038178339667.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9027307038178339667.correct : P9027307038178339667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P9027307038178339667.a, A122653.P2879239991648145167.a] [A001078, A001078.P5768478573712416427.a]

end A122653

/-! ## A122653.P15774989126333968083

`floor(A004291(n)/2)`
-/

namespace A122653.P15774989126333968083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004291 n : ℚ) / 2⌋

end

end A122653.P15774989126333968083

namespace A122653

/-- `floor(A004291(n)/2)` -/
def P15774989126333968083.Spec : Prop :=
  ∀ n, P15774989126333968083.a n = A122653 n

end A122653

/-! ## A122653.P8809713942467084292

`3/2*A122652(n)`
-/

namespace A122653.P8809713942467084292
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A122652 n : ℚ)

end

end A122653.P8809713942467084292

namespace A122653

/-- `3/2*A122652(n)` -/
def P8809713942467084292.Spec : Prop :=
  ∀ n, P8809713942467084292.a n = (A122653 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8809713942467084292.correct : P8809713942467084292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P8809713942467084292.a, A122653.P2879239991648145167.a] [A122652, A122652.P586422497315091442.a]

end A122653

/-! ## A122653.P5128443248772314656

`A122652(n)+A001078(n)`
-/

namespace A122653.P5128443248772314656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122652 n + A001078 n

end

end A122653.P5128443248772314656

namespace A122653

/-- `A122652(n)+A001078(n)` -/
def P5128443248772314656.Spec : Prop :=
  ∀ n, P5128443248772314656.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5128443248772314656.correct : P5128443248772314656.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P5128443248772314656.a, A122653.P2879239991648145167.a] [A001078, A001078.P5768478573712416427.a, A122652, A122652.P586422497315091442.a]

end A122653

/-! ## A122653.P10788819298131954205

`A054320(n)-A001079(n)`
-/

namespace A122653.P10788819298131954205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054320 n - A001079 n

end

end A122653.P10788819298131954205

namespace A122653

/-- `A054320(n)-A001079(n)` -/
def P10788819298131954205.Spec : Prop :=
  ∀ n, P10788819298131954205.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10788819298131954205.correct : P10788819298131954205.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P10788819298131954205.a, A122653.P2879239991648145167.a] [A001079, A001079.P5709941662240548588.a, A054320, A054320.P13654860824355659797.a]

end A122653

/-! ## A122653.P14204347646981791889

`Δ[A098297(n)]-A001079(n)`
-/

namespace A122653.P14204347646981791889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A001079 n

end

end A122653.P14204347646981791889

namespace A122653

/-- `Δ[A098297(n)]-A001079(n)` -/
def P14204347646981791889.Spec : Prop :=
  ∀ n, P14204347646981791889.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14204347646981791889.correct : P14204347646981791889.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P14204347646981791889.f1, A122653.P14204347646981791889.a, A122653.P2879239991648145167.a] [A001079, A001079.P5709941662240548588.a, A098297, A098297.P14684059027801318015.a]

end A122653

/-! ## A122653.P12930941311384290232

`A157084(n)+1-A001079(n)`
-/

namespace A122653.P12930941311384290232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157084 n + (1 - A001079 n)

end

end A122653.P12930941311384290232

namespace A122653

/-- `A157084(n)+1-A001079(n)` -/
def P12930941311384290232.Spec : Prop :=
  ∀ n, P12930941311384290232.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12930941311384290232.correct : P12930941311384290232.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P12930941311384290232.a, A122653.P2879239991648145167.a] [A001079, A001079.P5709941662240548588.a, A157084, A157084.P1974733518547052363.a]

end A122653

/-! ## A122653.P11719411621566983454

`A142238(2*n)-A001079(n)`
-/

namespace A122653.P11719411621566983454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142238 (2 * n) - A001079 n

end

end A122653.P11719411621566983454

namespace A122653

/-- `A142238(2*n)-A001079(n)` -/
def P11719411621566983454.Spec : Prop :=
  ∀ n, P11719411621566983454.a n = A122653 n

end A122653

/-! ## A122653.P6894165029309720911

`2*(A077251(n)-A138288(n))`
-/

namespace A122653.P6894165029309720911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A077251 n - A138288 n)

end

end A122653.P6894165029309720911

namespace A122653

/-- `2*(A077251(n)-A138288(n))` -/
def P6894165029309720911.Spec : Prop :=
  ∀ n, P6894165029309720911.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6894165029309720911.correct : P6894165029309720911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P6894165029309720911.a, A122653.P2879239991648145167.a] [A077251, A077251.P9523289927858477133.a, A138288, A138288.P14569179554426450410.a, A001078, A001078.P5768478573712416427.a, A054320, A054320.P13654860824355659797.a]

end A122653

/-! ## A122653.P6480156276312769839

`A077251(n)-A152448(2*n)`
-/

namespace A122653.P6480156276312769839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077251 n - A152448 (2 * n)

end

end A122653.P6480156276312769839

namespace A122653

/-- `A077251(n)-A152448(2*n)` -/
def P6480156276312769839.Spec : Prop :=
  ∀ n, P6480156276312769839.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6480156276312769839.correct : P6480156276312769839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P6480156276312769839.a, A122653.P2879239991648145167.a] [A077251, A077251.P9523289927858477133.a, A152448, A152448.P3201688445814503299.a]

end A122653

/-! ## A122653.P7976410911834730990

`A259594(2*n)-A001079(n)`
-/

namespace A122653.P7976410911834730990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259594 (2 * n) - A001079 n

end

end A122653.P7976410911834730990

namespace A122653

/-- `A259594(2*n)-A001079(n)` -/
def P7976410911834730990.Spec : Prop :=
  ∀ n, P7976410911834730990.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7976410911834730990.correct : P7976410911834730990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P7976410911834730990.a, A122653.P2879239991648145167.a] [A001079, A001079.P5709941662240548588.a, A259594, A259594.P8555540854247109066.a]

end A122653

/-! ## A122653.P9791561979574185945

`n/A004277(n)*A004291(n)`
-/

namespace A122653.P9791561979574185945
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A004277 n : ℚ) * (A004291 n : ℚ)

end

end A122653.P9791561979574185945

namespace A122653

/-- `n/A004277(n)*A004291(n)` -/
def P9791561979574185945.Spec : Prop :=
  ∀ n, P9791561979574185945.a n = (A122653 n : ℚ)

end A122653

/-! ## A122653.P7312936345787900599

`A129444(2*n+1)+A105038(n)`
-/

namespace A122653.P7312936345787900599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129444 (2 * n + 1) + A105038 n

end

end A122653.P7312936345787900599

namespace A122653

/-- `A129444(2*n+1)+A105038(n)` -/
def P7312936345787900599.Spec : Prop :=
  ∀ n, P7312936345787900599.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7312936345787900599.correct : P7312936345787900599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P7312936345787900599.a, A122653.P2879239991648145167.a] [A105038, A105038.P11189707905644348297.a, A129444, A129444.P9566826332152955817.a]

end A122653

/-! ## A122653.P13707394561618391934

`A080806(2*n+1)-A072256(n)`
-/

namespace A122653.P13707394561618391934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080806 (2 * n + 1) - A072256 n

end

end A122653.P13707394561618391934

namespace A122653

/-- `A080806(2*n+1)-A072256(n)` -/
def P13707394561618391934.Spec : Prop :=
  ∀ n, P13707394561618391934.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13707394561618391934.correct : P13707394561618391934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P13707394561618391934.a, A122653.P2879239991648145167.a] [A072256, A072256.P9120941789255463504.a, A080806, A080806.P3674201817425840537.a]

end A122653

/-! ## A122653.P2585236628971414000

`A080873(2*n+1)-A072256(n)`
-/

namespace A122653.P2585236628971414000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080873 (2 * n + 1) - A072256 n

end

end A122653.P2585236628971414000

namespace A122653

/-- `A080873(2*n+1)-A072256(n)` -/
def P2585236628971414000.Spec : Prop :=
  ∀ n, P2585236628971414000.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2585236628971414000.correct : P2585236628971414000.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P2585236628971414000.a, A122653.P2879239991648145167.a] [A072256, A072256.P9120941789255463504.a, A080873, A080873.P4260100937000409475.a]

end A122653

/-! ## A122653.P2906619747121468874

`A072256(n+1)-A080874(2*n)`
-/

namespace A122653.P2906619747121468874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072256 (n + 1) - A080874 (2 * n)

end

end A122653.P2906619747121468874

namespace A122653

/-- `A072256(n+1)-A080874(2*n)` -/
def P2906619747121468874.Spec : Prop :=
  ∀ n, P2906619747121468874.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2906619747121468874.correct : P2906619747121468874.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P2906619747121468874.a, A122653.P2879239991648145167.a] [A072256, A072256.P9120941789255463504.a, A080874, A080874.P2681462505490945935.a]

end A122653

/-! ## A122653.P8390304911613567860

`A152448(2*n+1)-A001079(n)`
-/

namespace A122653.P8390304911613567860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152448 (2 * n + 1) - A001079 n

end

end A122653.P8390304911613567860

namespace A122653

/-- `A152448(2*n+1)-A001079(n)` -/
def P8390304911613567860.Spec : Prop :=
  ∀ n, P8390304911613567860.a n = A122653 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8390304911613567860.correct : P8390304911613567860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122653] [A122653.P8390304911613567860.a, A122653.P2879239991648145167.a] [A001079, A001079.P5709941662240548588.a, A152448, A152448.P3201688445814503299.a]

end A122653

/-!
# A122654: Smallest prime p such that p^2 equal to the sum of 2n+1 consecutive odd primes, or 1 if such a prime does not exist.

The programs for A122654, there is no canonical definition to state claims against.
-/

/-! ## A122654.P11253964818832045957

`p?[xor(A262902(n+1), A290136(n+1))]`
-/

namespace A122654.P11253964818832045957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A262902 (n + 1)) (A290136 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A122654.P11253964818832045957

/-!
# A122656: a(n) = n*floor(n/2)^2.

The programs for A122656, the canonical program `A122656.P10622000444416850362` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122656 has offset 0).

The definition of A122656 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*floor(n/2)²` (program `A122656.P10622000444416850362`, by `A122656.P10622000444416850362.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122656.P10622000444416850362

`n*floor(n/2)²`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122656

/-- `n*floor(n/2)²` -/
def P10622000444416850362.Spec : Prop :=
  ∀ n, P10622000444416850362.a n = A122656 n

theorem P10622000444416850362.correct : P10622000444416850362.Spec := by
  intro n
  simp only [A122656]

end A122656

/-! ## A122656.P11086038102886732315

`ogf((2x^2+x^3+7x^4+x^5+x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A122656.P11086038102886732315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 1, 7, 1, 1] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A122656.P11086038102886732315

namespace A122656

/-- `ogf((2x^2+x^3+7x^4+x^5+x^6)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P11086038102886732315.Spec : Prop :=
  ∀ n, P11086038102886732315.a n = A122656 n

end A122656

/-! ## A122656.P12743686823339675469

`and(n, -2)²*n/4`
-/

namespace A122656.P12743686823339675469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-2) ^ 2 * (n : ℤ) : ℚ) / 4

end

end A122656.P12743686823339675469

namespace A122656

/-- `and(n, -2)²*n/4` -/
def P12743686823339675469.Spec : Prop :=
  ∀ n, P12743686823339675469.a n = (A122656 n : ℚ)

end A122656

/-! ## A122656.P16377715155198712779

`(or(1, n)-1)²*n/4`
-/

namespace A122656.P16377715155198712779
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((Nat.lor 1 n : ℤ) - 1) ^ 2 * (n : ℤ) : ℚ) / 4

end

end A122656.P16377715155198712779

namespace A122656

/-- `(or(1, n)-1)²*n/4` -/
def P16377715155198712779.Spec : Prop :=
  ∀ n, P16377715155198712779.a n = (A122656 n : ℚ)

end A122656

/-! ## A122656.P1691788500436865535

`n*(n%2-n)²/4`
-/

namespace A122656.P1691788500436865535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * (((n % 2 : ℕ) : ℤ) - (n : ℤ)) ^ 2 : ℚ) / 4

end

end A122656.P1691788500436865535

namespace A122656

/-- `n*(n%2-n)²/4` -/
def P1691788500436865535.Spec : Prop :=
  ∀ n, P1691788500436865535.a n = (A122656 n : ℚ)

end A122656

/-! ## A122656.P10614216425132408047

`(n-and(1, n))²*n/4`
-/

namespace A122656.P10614216425132408047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - (Nat.land 1 n : ℤ)) ^ 2 * (n : ℤ) : ℚ) / 4

end

end A122656.P10614216425132408047

namespace A122656

/-- `(n-and(1, n))²*n/4` -/
def P10614216425132408047.Spec : Prop :=
  ∀ n, P10614216425132408047.a n = (A122656 n : ℚ)

end A122656

/-! ## A122656.P1452991579154491295

`n/2*and(n, -2)²/2`
-/

namespace A122656.P1452991579154491295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (Int.land (n : ℤ) (-2) ^ 2 : ℚ) / 2

end

end A122656.P1452991579154491295

namespace A122656

/-- `n/2*and(n, -2)²/2` -/
def P1452991579154491295.Spec : Prop :=
  ∀ n, P1452991579154491295.a n = (A122656 n : ℚ)

end A122656

/-! ## A122656.P5518930309065861084

`ceil(n*xor(1, or(1, n))²/4)`
-/

namespace A122656.P5518930309065861084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) * ((Nat.xor 1 (Nat.lor 1 n) ^ 2 : ℚ) / 4)⌉

end

end A122656.P5518930309065861084

namespace A122656

/-- `ceil(n*xor(1, or(1, n))²/4)` -/
def P5518930309065861084.Spec : Prop :=
  ∀ n, P5518930309065861084.a n = A122656 n

end A122656

/-! ## A122656.P14824616934668615940

`n/2*and(n, -2)^2/2`
-/

namespace A122656.P14824616934668615940
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (Int.land (n : ℤ) (-2) ^ 2 : ℚ) / 2

end

end A122656.P14824616934668615940

namespace A122656

/-- `n/2*and(n, -2)^2/2` -/
def P14824616934668615940.Spec : Prop :=
  ∀ n, P14824616934668615940.a n = (A122656 n : ℚ)

end A122656

/-! ## A122656.P15842017275858694770

`n*∑[1-a(n-1)]²` with `a(0)=0, a(1)=0`
-/

namespace A122656.P15842017275858694770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A122656.P15842017275858694770

namespace A122656

/-- `n*∑[1-a(n-1)]²` -/
def P15842017275858694770.Spec : Prop :=
  ∀ n, P15842017275858694770.a n = A122656 n

end A122656

/-! ## A122656.P8925002328503659871

`n*∑[gcd(n, a(n-1))-1]` with `a(0)=0`
-/

namespace A122656.P8925002328503659871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (Int.gcd (n : ℤ) (f1 (n - 1)) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122656.P8925002328503659871

namespace A122656

/-- `n*∑[gcd(n, a(n-1))-1]` -/
def P8925002328503659871.Spec : Prop :=
  ∀ n, P8925002328503659871.a n = A122656 n

end A122656

/-! ## A122656.P12100852347055697028

`n*(∑[floor(n/a(n-1))]-(n+1))` with `a(0)=1`
-/

namespace A122656.P12100852347055697028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊(n : ℚ) / (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ))

end

end A122656.P12100852347055697028

namespace A122656

/-- `n*(∑[floor(n/a(n-1))]-(n+1))` -/
def P12100852347055697028.Spec : Prop :=
  ∀ n, P12100852347055697028.a n = A122656 n

end A122656

/-! ## A122656.P3603000823989258899

`n*∑[and(n-1, n-1-a(n-1))]` with `a(0)=0`
-/

namespace A122656.P3603000823989258899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  Int.land ((n : ℤ) - 1) ((n : ℤ) - 1 - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122656.P3603000823989258899

namespace A122656

/-- `n*∑[and(n-1, n-1-a(n-1))]` -/
def P3603000823989258899.Spec : Prop :=
  ∀ n, P3603000823989258899.a n = A122656 n

end A122656

/-! ## A122656.P1181478978910748779

`A212760(n)-(A168077(n)+A129194(n+1))`
-/

namespace A122656.P1181478978910748779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212760 n - (A168077 n + A129194 (n + 1))

end

end A122656.P1181478978910748779

namespace A122656

/-- `A212760(n)-(A168077(n)+A129194(n+1))` -/
def P1181478978910748779.Spec : Prop :=
  ∀ n, P1181478978910748779.a n = A122656 n

end A122656

/-! ## A122656.P5848604353572030063

`-(A001489(n)*A008217(2*n))`
-/

namespace A122656.P5848604353572030063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A001489 n * A008217 (2 * n))

end

end A122656.P5848604353572030063

namespace A122656

/-- `-(A001489(n)*A008217(2*n))` -/
def P5848604353572030063.Spec : Prop :=
  ∀ n, P5848604353572030063.a n = A122656 n

end A122656

/-! ## A122656.P14092204208044218397

`∑{#}[floor(n/2)-1, (2*#+1)*n]`
-/

namespace A122656.P14092204208044218397
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 * k + 1) * n

end

end A122656.P14092204208044218397

namespace A122656

/-- `∑{#}[floor(n/2)-1, (2*#+1)*n]` -/
def P14092204208044218397.Spec : Prop :=
  ∀ n, (P14092204208044218397.a n : ℤ) = A122656 n

end A122656

/-! ## A122656.P10034565507840942149

`∑{#}[n-1, (floor(n/2)+C(#, n))²]`
-/

namespace A122656.P10034565507840942149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (⌊(n : ℚ) / 2⌋ + (Nat.choose k n : ℤ)) ^ 2

end

end A122656.P10034565507840942149

namespace A122656

/-- `∑{#}[n-1, (floor(n/2)+C(#, n))²]` -/
def P10034565507840942149.Spec : Prop :=
  ∀ n, P10034565507840942149.a n = A122656 n

end A122656

/-! ## A122656.P6094851507687019603

`∑{#}[n-1, floor(n/2)²-C(#, n)]`
-/

namespace A122656.P6094851507687019603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (⌊(n : ℚ) / 2⌋ ^ 2 - (Nat.choose k n : ℤ))

end

end A122656.P6094851507687019603

namespace A122656

/-- `∑{#}[n-1, floor(n/2)²-C(#, n)]` -/
def P6094851507687019603.Spec : Prop :=
  ∀ n, P6094851507687019603.a n = A122656 n

end A122656

/-! ## A122656.P17169391633186772723

`A004526(n)²*A001787(n)/A011782(n)`
-/

namespace A122656.P17169391633186772723
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004526 n ^ 2 * A001787 n : ℚ) / (A011782 n : ℚ)

end

end A122656.P17169391633186772723

namespace A122656

/-- `A004526(n)²*A001787(n)/A011782(n)` -/
def P17169391633186772723.Spec : Prop :=
  ∀ n, P17169391633186772723.a n = (A122656 n : ℚ)

end A122656

/-!
# A122657: a(n) = if n mod 2 = 1 then (n^2-1)*n^3/4 else n^5/4.

The programs for A122657, the canonical program `A122657.P9503992828502050266` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122657 has offset 0).

The definition of A122657 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122657.P9503992828502050266

`(n^5-n%2*n^3)/4`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122657

/-- `(n^5-n%2*n^3)/4` -/
def P9503992828502050266.Spec : Prop :=
  ∀ n, P9503992828502050266.a n = (A122657 n : ℚ)

end A122657

/-! ## A122657.P16288226336500715724

`ogf((8x^2+38x^3+124x^4+140x^5+124x^6+38x^7+8x^8)/(1-2x-3x^2+8x^3+2x^4-12x^5+2x^6+8x^7-3x^8-2x^9+x^10))`
-/

namespace A122657.P16288226336500715724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8, 38, 124, 140, 124, 38, 8] [1, -2, -3, 8, 2, -12, 2, 8, -3, -2, 1] n

end

end A122657.P16288226336500715724

namespace A122657

/-- `ogf((8x^2+38x^3+124x^4+140x^5+124x^6+38x^7+8x^8)/(1-2x-3x^2+8x^3+2x^4-12x^5+2x^6+8x^7-3x^8-2x^9+x^10))` -/
def P16288226336500715724.Spec : Prop :=
  ∀ n, P16288226336500715724.a n = A122657 n

end A122657

/-! ## A122657.P9055797769713852855

`floor((n/2)²)*n^3`
-/

namespace A122657.P9055797769713852855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℚ) / 2) ^ 2⌋ * (n ^ 3 : ℤ)

end

end A122657.P9055797769713852855

namespace A122657

/-- `floor((n/2)²)*n^3` -/
def P9055797769713852855.Spec : Prop :=
  ∀ n, P9055797769713852855.a n = A122657 n

end A122657

/-! ## A122657.P6758979560426907763

`∑[and(n, -2)]*n^3/2`
-/

namespace A122657.P6758979560426907763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) * (n ^ 3 : ℤ) : ℤ) : ℚ) / 2

end

end A122657.P6758979560426907763

namespace A122657

/-- `∑[and(n, -2)]*n^3/2` -/
def P6758979560426907763.Spec : Prop :=
  ∀ n, P6758979560426907763.a n = (A122657 n : ℚ)

end A122657

/-! ## A122657.P13094226792092368775

`n^3*∑[a(n-2)+1]` with `a(0)=0, a(1)=0`
-/

namespace A122657.P13094226792092368775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122657.P13094226792092368775

namespace A122657

/-- `n^3*∑[a(n-2)+1]` -/
def P13094226792092368775.Spec : Prop :=
  ∀ n, (P13094226792092368775.a n : ℤ) = A122657 n

end A122657

/-! ## A122657.P11265721292356686734

`floor((∑[n]-∑[and(1, n)])*n²*n/2)`
-/

namespace A122657.P11265721292356686734
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)) * (n ^ 2 : ℤ) : ℚ) * ((n : ℚ) / 2)⌋

end

end A122657.P11265721292356686734

namespace A122657

/-- `floor((∑[n]-∑[and(1, n)])*n²*n/2)` -/
def P11265721292356686734.Spec : Prop :=
  ∀ n, P11265721292356686734.a n = A122657 n

end A122657

/-! ## A122657.P1341154063012209136

`A000578(n)*A007590(n)/2`
-/

namespace A122657.P1341154063012209136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 n * A007590 n : ℚ) / 2

end

end A122657.P1341154063012209136

namespace A122657

/-- `A000578(n)*A007590(n)/2` -/
def P1341154063012209136.Spec : Prop :=
  ∀ n, P1341154063012209136.a n = (A122657 n : ℚ)

end A122657

/-! ## A122657.P4172674826043477234

`A000583(n)*A002620(n)/(C(n, n²)+n)`
-/

namespace A122657.P4172674826043477234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000583 n * A002620 n : ℚ) / (Nat.choose n (n ^ 2) + n : ℚ)

end

end A122657.P4172674826043477234

namespace A122657

/-- `A000583(n)*A002620(n)/(C(n, n²)+n)` -/
def P4172674826043477234.Spec : Prop :=
  ∀ n, P4172674826043477234.a n = (A122657 n : ℚ)

end A122657

/-!
# A122658: a(n) = if n mod 2 = 1 then n^3*(n-1)^2/2 else n^5/2.

The programs for A122658, the canonical program `A122658.P5605724143703860257` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122658 has offset 0).

The definition of A122658 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122658.P5605724143703860257

`ogf((16x^2+38x^3+378x^4+298x^5+758x^6+226x^7+190x^8+14x^9+2x^10)/(1-x-5x^2+5x^3+10x^4-10x^5-10x^6+10x^7+5x^8-5x^9-x^10+x^11))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122658

/-- `ogf((16x^2+38x^3+378x^4+298x^5+758x^6+226x^7+190x^8+14x^9+2x^10)/(1-x-5x^2+5x^3+10x^4-10x^5-10x^6+10x^7+5x^8-5x^9-x^10+x^11))` -/
def P5605724143703860257.Spec : Prop :=
  ∀ n, P5605724143703860257.a n = A122658 n

theorem P5605724143703860257.correct : P5605724143703860257.Spec := by
  intro n
  simp only [A122658]

end A122658

/-! ## A122658.P707224721326350976

`2*floor(n/2)²*n^3`
-/

namespace A122658.P707224721326350976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (⌊(n : ℚ) / 2⌋ ^ 2 * (n ^ 3 : ℤ))

end

end A122658.P707224721326350976

namespace A122658

/-- `2*floor(n/2)²*n^3` -/
def P707224721326350976.Spec : Prop :=
  ∀ n, P707224721326350976.a n = A122658 n

end A122658

/-! ## A122658.P1137776221520767425

`(n%2-n)²*n^3/2`
-/

namespace A122658.P1137776221520767425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((((n % 2 : ℕ) : ℤ) - (n : ℤ)) ^ 2 * (n ^ 3 : ℤ) : ℚ) / 2

end

end A122658.P1137776221520767425

namespace A122658

/-- `(n%2-n)²*n^3/2` -/
def P1137776221520767425.Spec : Prop :=
  ∀ n, P1137776221520767425.a n = (A122658 n : ℚ)

end A122658

/-! ## A122658.P4982399875041307710

`A122656(n)+A056220(n)*A122656(n)`
-/

namespace A122658.P4982399875041307710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122656 n + A056220 n * A122656 n

end

end A122658.P4982399875041307710

namespace A122658

/-- `A122656(n)+A056220(n)*A122656(n)` -/
def P4982399875041307710.Spec : Prop :=
  ∀ n, P4982399875041307710.a n = A122658 n

end A122658

/-! ## A122658.P12658281565553202691

`-(A001489(n)*A008217(2*n)*A001105(n))`
-/

namespace A122658.P12658281565553202691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A001489 n * A008217 (2 * n) * A001105 n)

end

end A122658.P12658281565553202691

namespace A122658

/-- `-(A001489(n)*A008217(2*n)*A001105(n))` -/
def P12658281565553202691.Spec : Prop :=
  ∀ n, P12658281565553202691.a n = A122658 n

end A122658

/-!
# A122659: Cubes whose digits occur exactly twice.

The programs for A122659, there is no canonical definition to state claims against.
-/

/-! ## A122659.P18357368899341314959

`A052052(comp[C(2*n, 3)])`
-/

namespace A122659.P18357368899341314959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052052 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A122659.P18357368899341314959

/-! ## A122659.P11609545714826474175

`A052051(comp[n*comp[3*n]²])^3`
-/

namespace A122659.P11609545714826474175
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052051 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) ^ 3

end

end A122659.P11609545714826474175

/-! ## A122659.P11159001709746251982

`∪[A052052(A005117(n+1)), A052052(n+5)]`
-/

namespace A122659.P11159001709746251982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052052 (A005117 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052052 (n + 5)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A122659.P11159001709746251982

/-!
# A122667: a(n) = d(n)_d(n) = A122618(d(n)), where d = A000005, and A122618 = "n read in base n".

The programs for A122667, the canonical program `A122667.P6559643357923191415` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122667 has offset 1).

The definition of A122667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122667.P7319764017147325131

`A122618(A000005(n+1))`
-/

namespace A122667.P7319764017147325131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (A000005 (n + 1)).toNat

end

end A122667.P7319764017147325131

namespace A122667

/-- `A122618(A000005(n+1))` -/
def P7319764017147325131.Spec : Prop :=
  ∀ n, P7319764017147325131.a n = A122667 (n + 1)

end A122667

/-! ## A122667.P2072587859469580278

`A122618(round(∑{d}[n+1, root(#, 2*n+1)]))`
-/

namespace A122667.P2072587859469580278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122618 (SequenceMachineLib.roundAway (∑ d ∈ Nat.divisors (f1 n), (d : ℝ) ^ (1 / (2 * n + 1 : ℝ)))).toNat

end

end A122667.P2072587859469580278

namespace A122667

/-- `A122618(round(∑{d}[n+1, root(#, 2*n+1)]))` -/
def P2072587859469580278.Spec : Prop :=
  ∀ n, P2072587859469580278.a n = A122667 (n + 1)

end A122667

/-! ## A122667.P6559643357923191415

`A083292(∑{d}[n+1, (n+1)/lcm(#, n+1)])`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A122667

/-- `A083292(∑{d}[n+1, (n+1)/lcm(#, n+1)])` -/
def P6559643357923191415.Spec : Prop :=
  ∀ n, P6559643357923191415.a n = A122667 (n + 1)

theorem P6559643357923191415.correct : P6559643357923191415.Spec := by
  intro n
  simp only [A122667, Nat.add_sub_cancel]

end A122667

/-! ## A122667.P5390219042385747018

`A117804(A000005(A100577(n+1)))`
-/

namespace A122667.P5390219042385747018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117804 (A000005 (A100577 (n + 1)).toNat).toNat

end

end A122667.P5390219042385747018

namespace A122667

/-- `A117804(A000005(A100577(n+1)))` -/
def P5390219042385747018.Spec : Prop :=
  ∀ n, P5390219042385747018.a n = A122667 (n + 1)

end A122667

/-! ## A122667.P18271213649724781064

`A301373(A301373(∏{e}[n+1, #+1]))`
-/

namespace A122667.P18271213649724781064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A301373 (A301373 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))).toNat

end

end A122667.P18271213649724781064

namespace A122667

/-- `A301373(A301373(∏{e}[n+1, #+1]))` -/
def P18271213649724781064.Spec : Prop :=
  ∀ n, P18271213649724781064.a n = A122667 (n + 1)

end A122667

/-! ## A122667.P3169546474366873775

`A002473(A046951((n+1)²))`
-/

namespace A122667.P3169546474366873775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002473 (A046951 ((n + 1) ^ 2)).toNat

end

end A122667.P3169546474366873775

namespace A122667

/-- `A002473(A046951((n+1)²))` -/
def P3169546474366873775.Spec : Prop :=
  ∀ n, P3169546474366873775.a n = A122667 (n + 1)

end A122667

/-!
# A122668: a(n) = d(n)_n where d() = A000005.

The programs for A122668, there is no canonical definition to state claims against.
-/

/-! ## A122668.P1381026290915555568

`A335205(A334954(1+n))%A335126(n+1)`
-/

namespace A122668.P1381026290915555568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A335205 (A334954 (1 + n)).toNat) (A335126 (n + 1))

end

end A122668.P1381026290915555568

/-! ## A122668.P12317246178281303089

`A349190(∏{e}[1+n, #+1])`
-/

namespace A122668.P12317246178281303089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349190 (∏ p ∈ Nat.primeFactors (f1 n), (Nat.factorization (f1 n) p + 1))

end

end A122668.P12317246178281303089

/-!
# A122669: Number of nontrivial arithmetic progressions of primes between n and 2n.

The programs for A122669, there is no canonical definition to state claims against.
-/

/-! ## A122669.P739036127526113769

`A025436(A289892(∑[A025436(n)]))`
-/

namespace A122669.P739036127526113769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025436 (A289892 (∑ j ∈ Finset.range (n + 1), f1 j).toNat).toNat

end

end A122669.P739036127526113769

/-!
# A122670: If n mod 4 = 2 or n mod 4 = 3 then a(n) = 0 else let m=floor(n/4), then a(n) = (2*m)!/m!.

The programs for A122670, the canonical program `A122670.P15897592930305815313` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122670 has offset 0).

The definition of A122670 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 212 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122670.P15897592930305815313

`(or(1, n)-3)*a(n-4)` with `a(0)=1, a(1)=1, a(2)=0, a(3)=0`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122670

/-- `(or(1, n)-3)*a(n-4)` -/
def P15897592930305815313.Spec : Prop :=
  ∀ n, P15897592930305815313.a n = A122670 n

theorem P15897592930305815313.correct : P15897592930305815313.Spec := by
  intro n
  simp only [A122670]

end A122670

/-! ## A122670.P9940204697762161124

`A037224(or(1, n))`
-/

namespace A122670.P9940204697762161124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037224 (Nat.lor 1 n)

end

end A122670.P9940204697762161124

namespace A122670

/-- `A037224(or(1, n))` -/
def P9940204697762161124.Spec : Prop :=
  ∀ n, P9940204697762161124.a n = A122670 n

end A122670

/-! ## A122670.P2422905604563163720

`lcm((-1)^n, A067994(floor(n/2)))`
-/

namespace A122670.P2422905604563163720
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) (A067994 ⌊(n : ℚ) / 2⌋.toNat)

end

end A122670.P2422905604563163720

namespace A122670

/-- `lcm((-1)^n, A067994(floor(n/2)))` -/
def P2422905604563163720.Spec : Prop :=
  ∀ n, (P2422905604563163720.a n : ℤ) = A122670 n

end A122670

/-! ## A122670.P16260128175697416689

`abs(A067994(A004526(n)))`
-/

namespace A122670.P16260128175697416689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 (A004526 n).toNat|

end

end A122670.P16260128175697416689

namespace A122670

/-- `abs(A067994(A004526(n)))` -/
def P16260128175697416689.Spec : Prop :=
  ∀ n, P16260128175697416689.a n = A122670 n

end A122670

/-! ## A122670.P7072216383059197513

`abs(A067994(n-A110654(n)))`
-/

namespace A122670.P7072216383059197513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 ((n : ℤ) - A110654 n).toNat|

end

end A122670.P7072216383059197513

namespace A122670

/-- `abs(A067994(n-A110654(n)))` -/
def P7072216383059197513.Spec : Prop :=
  ∀ n, P7072216383059197513.a n = A122670 n

end A122670

/-! ## A122670.P18405625307718315279

`abs(A067994(n-abs(A001057(n))))`
-/

namespace A122670.P18405625307718315279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A067994 ((n : ℤ) - |A001057 n|).toNat)|

end

end A122670.P18405625307718315279

namespace A122670

/-- `abs(A067994(n-abs(A001057(n))))` -/
def P18405625307718315279.Spec : Prop :=
  ∀ n, P18405625307718315279.a n = A122670 n

end A122670

/-! ## A122670.P13707142239917854265

`abs(A067994(n-∑[A000035(n)]))`
-/

namespace A122670.P13707142239917854265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A067994 ((n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j).toNat|

end

end A122670.P13707142239917854265

namespace A122670

/-- `abs(A067994(n-∑[A000035(n)]))` -/
def P13707142239917854265.Spec : Prop :=
  ∀ n, P13707142239917854265.a n = A122670 n

end A122670

/-! ## A122670.P816094032711838824

`A067147(∑[A142150(n)])`
-/

namespace A122670.P816094032711838824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A142150 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067147 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A122670.P816094032711838824

namespace A122670

/-- `A067147(∑[A142150(n)])` -/
def P816094032711838824.Spec : Prop :=
  ∀ n, P816094032711838824.a n = A122670 n

end A122670

/-! ## A122670.P481736222001246205

`A067147(A008805(n)+1)/A008619(n)`
-/

namespace A122670.P481736222001246205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A067147 (A008805 n + 1).toNat : ℚ) / (A008619 n : ℚ)

end

end A122670.P481736222001246205

namespace A122670

/-- `A067147(A008805(n)+1)/A008619(n)` -/
def P481736222001246205.Spec : Prop :=
  ∀ n, P481736222001246205.a n = (A122670 n : ℚ)

end A122670

/-! ## A122670.P298621307924417842

`A138108(A110660(n))`
-/

namespace A122670.P298621307924417842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138108 (A110660 n).toNat

end

end A122670.P298621307924417842

namespace A122670

/-- `A138108(A110660(n))` -/
def P298621307924417842.Spec : Prop :=
  ∀ n, P298621307924417842.a n = A122670 n

end A122670

/-!
# A122671: Number of catacondensed coronoid systems with n hexagons with a single hole.

The programs for A122671, there is no canonical definition to state claims against.
-/

/-! ## A122671.P14614049973075078825

`xor(A025638(n+1), A274427(A150976(n)))`
-/

namespace A122671.P14614049973075078825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A025638 (n + 1)) (A274427 (A150976 n).toNat)

end

end A122671.P14614049973075078825

/-!
# A122673: Number of animals with n nodes generated from the simple cubic lattice.

The programs for A122673, there is no canonical definition to state claims against.
-/

/-! ## A122673.P12611548602353158744

`A382303(n²+1)+1`
-/

namespace A122673.P12611548602353158744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382303 (n ^ 2 + 1) + 1

end

end A122673.P12611548602353158744

/-!
# A122674: Number of trees with n nodes generated from the simple cubic lattice.

The programs for A122674, there is no canonical definition to state claims against.
-/

/-! ## A122674.P11043918872025901688

`floor(∑[n+5]^((n+1)/5)²)`
-/

namespace A122674.P11043918872025901688
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) ^ (((n + 1 : ℚ) / 5) ^ 2 : ℝ)⌋

end

end A122674.P11043918872025901688

/-!
# A122675: Number of "fragments" with n nodes generated from the simple cubic lattice.

The programs for A122675, there is no canonical definition to state claims against.
-/

/-! ## A122675.P14477488988767333785

`4*A089858(3*a(n-2))+1` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A122675.P14477488988767333785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  4 * A089858 (3 * a (n - 2)).toNat + 1

end

end A122675.P14477488988767333785

/-! ## A122675.P14270575582942826686

`A389584(A094433(n))`
-/

namespace A122675.P14270575582942826686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389584 (A094433 n).toNat

end

end A122675.P14270575582942826686

/-!
# A122676: Number of unbranched catacondensed azulenoids with n carbon atoms and C_s symmetry.

The programs for A122676, there is no canonical definition to state claims against.
-/

/-! ## A122676.P9203980291767609268

`A102121(n)*A104872(A092754(n+1))`
-/

namespace A122676.P9203980291767609268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102121 n * A104872 (A092754 (n + 1)).toNat

end

end A122676.P9203980291767609268

/-! ## A122676.P5596831191132406525

`A350355(A001372(n))`
-/

namespace A122676.P5596831191132406525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350355 (A001372 n).toNat

end

end A122676.P5596831191132406525

/-!
# A122677: Number of catacondensed azulenoids with n carbon atoms.

The programs for A122677, there is no canonical definition to state claims against.
-/

/-! ## A122677.P167535164948397865

`A083691(n)-A135094(n)`
-/

namespace A122677.P167535164948397865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083691 n - A135094 n

end

end A122677.P167535164948397865

/-! ## A122677.P16116558316809078475

`∑[xor(A001003(n), A293137(n))]`
-/

namespace A122677.P16116558316809078475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A001003 n) (A293137 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122677.P16116558316809078475

/-! ## A122677.P9268293507966470960

`∑[xor(A001003(n), A316355(n))]`
-/

namespace A122677.P9268293507966470960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A001003 n) (A316355 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122677.P9268293507966470960

/-!
# A122678: Invariant number of polygons of n-circum-C_5 H_5 systems.

The programs for A122678, the canonical program `A122678.P7367556844513722558` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122678 has offset 1).

The definition of A122678 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122678.P12496151213233165133

`ogf((1+2x+x^2)/(1-4x+4x^2-x^3))`
-/

namespace A122678.P12496151213233165133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -4, 4, -1] n

end

end A122678.P12496151213233165133

namespace A122678

/-- `ogf((1+2x+x^2)/(1-4x+4x^2-x^3))` -/
def P12496151213233165133.Spec : Prop :=
  ∀ n, P12496151213233165133.a n = A122678 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12496151213233165133.correct : P12496151213233165133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122678, Nat.add_sub_cancel, A122678.P12496151213233165133.a, A122678.P7367556844513722558.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A122678

/-! ## A122678.P7367556844513722558

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=1, a(1)=6, a(2)=21`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122678

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P7367556844513722558.Spec : Prop :=
  ∀ n, P7367556844513722558.a n = A122678 (n + 1)

theorem P7367556844513722558.correct : P7367556844513722558.Spec := by
  intro n
  simp only [A122678, Nat.add_sub_cancel]

end A122678

/-! ## A122678.P16280716974585114190

`A106729(n)-4`
-/

namespace A122678.P16280716974585114190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106729 n - 4

end

end A122678.P16280716974585114190

namespace A122678

/-- `A106729(n)-4` -/
def P16280716974585114190.Spec : Prop :=
  ∀ n, P16280716974585114190.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16280716974585114190.correct : P16280716974585114190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P16280716974585114190.a, A122678.P7367556844513722558.a] [A106729, A106729.P3124214939035701073.a]

end A122678

/-! ## A122678.P5389344526302367313

`5*A000045(2*(n+1)-1)-4`
-/

namespace A122678.P5389344526302367313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000045 (2 * (n + 1) - 1) - 4

end

end A122678.P5389344526302367313

namespace A122678

/-- `5*A000045(2*(n+1)-1)-4` -/
def P5389344526302367313.Spec : Prop :=
  ∀ n, P5389344526302367313.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5389344526302367313.correct : P5389344526302367313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P5389344526302367313.a, A122678.P7367556844513722558.a] [A000045, A000045.P11838749114346432762.a]

end A122678

/-! ## A122678.P1917988089311703737

`∑[ogf((1+2x+x^2)/(1-3x+x^2))]`
-/

namespace A122678.P1917988089311703737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122678.P1917988089311703737

namespace A122678

/-- `∑[ogf((1+2x+x^2)/(1-3x+x^2))]` -/
def P1917988089311703737.Spec : Prop :=
  ∀ n, P1917988089311703737.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P1917988089311703737.correct : P1917988089311703737.Spec := by
  sequence_tactic Tactics.keepers_merged [A122678] [A122678.P1917988089311703737.f1, A122678.P1917988089311703737.a, A122678.P7367556844513722558.a] []

end A122678

/-! ## A122678.P8849135738278241510

`record[a(n-2)-(a(n-1)+4)]` with `a(0)=1, a(1)=1`
-/

namespace A122678.P8849135738278241510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122678.P8849135738278241510

namespace A122678

/-- `record[a(n-2)-(a(n-1)+4)]` -/
def P8849135738278241510.Spec : Prop :=
  ∀ n, P8849135738278241510.a n = A122678 (n + 1)

end A122678

/-! ## A122678.P5211974316579661071

`record[a(n-2)-4-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A122678.P5211974316579661071
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - 4 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122678.P5211974316579661071

namespace A122678

/-- `record[a(n-2)-4-a(n-1)]` -/
def P5211974316579661071.Spec : Prop :=
  ∀ n, P5211974316579661071.a n = A122678 (n + 1)

end A122678

/-! ## A122678.P7574788999130631322

`3*a(n-1)+4-a(n-2)` with `a(0)=1, a(1)=6`
-/

namespace A122678.P7574788999130631322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * a (n - 1) + (4 - a (n - 2))

end

end A122678.P7574788999130631322

namespace A122678

/-- `3*a(n-1)+4-a(n-2)` -/
def P7574788999130631322.Spec : Prop :=
  ∀ n, P7574788999130631322.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7574788999130631322.correct : P7574788999130631322.Spec := by
  sequence_tactic Tactics.keepers_merged [A122678] [A122678.P7574788999130631322.a, A122678.P7367556844513722558.a] []

end A122678

/-! ## A122678.P6329786874473399624

`3*a(n-1)-(a(n-2)-4)` with `a(0)=1, a(1)=6`
-/

namespace A122678.P6329786874473399624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  3 * a (n - 1) - (a (n - 2) - 4)

end

end A122678.P6329786874473399624

namespace A122678

/-- `3*a(n-1)-(a(n-2)-4)` -/
def P6329786874473399624.Spec : Prop :=
  ∀ n, P6329786874473399624.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6329786874473399624.correct : P6329786874473399624.Spec := by
  sequence_tactic Tactics.keepers_merged [A122678] [A122678.P6329786874473399624.a, A122678.P7367556844513722558.a] []

end A122678

/-! ## A122678.P18246823447845877028

`∑[A054888(n)]`
-/

namespace A122678.P18246823447845877028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054888 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122678.P18246823447845877028

namespace A122678

/-- `∑[A054888(n)]` -/
def P18246823447845877028.Spec : Prop :=
  ∀ n, P18246823447845877028.a n = A122678 (n + 1)

end A122678

/-! ## A122678.P984074354221713903

`A246639(n)-7`
-/

namespace A122678.P984074354221713903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246639 n - 7

end

end A122678.P984074354221713903

namespace A122678

/-- `A246639(n)-7` -/
def P984074354221713903.Spec : Prop :=
  ∀ n, P984074354221713903.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P984074354221713903.correct : P984074354221713903.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P984074354221713903.a, A122678.P7367556844513722558.a] [A246639, A246639.P14654479637476100524.a]

end A122678

/-! ## A122678.P14151796075119514290

`A232584(n+1)/2`
-/

namespace A122678.P14151796075119514290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A232584 (n + 1) : ℚ) / 2

end

end A122678.P14151796075119514290

namespace A122678

/-- `A232584(n+1)/2` -/
def P14151796075119514290.Spec : Prop :=
  ∀ n, P14151796075119514290.a n = (A122678 (n + 1) : ℚ)

end A122678

/-! ## A122678.P6210425329772040953

`A289107(2*n)-1`
-/

namespace A122678.P6210425329772040953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289107 (2 * n) - 1

end

end A122678.P6210425329772040953

namespace A122678

/-- `A289107(2*n)-1` -/
def P6210425329772040953.Spec : Prop :=
  ∀ n, P6210425329772040953.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6210425329772040953.correct : P6210425329772040953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P6210425329772040953.a, A122678.P7367556844513722558.a] [A289107, A289107.P9206998376695501779.a]

end A122678

/-! ## A122678.P15831604467513987838

`5*A027941(n)+1`
-/

namespace A122678.P15831604467513987838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A027941 n + 1

end

end A122678.P15831604467513987838

namespace A122678

/-- `5*A027941(n)+1` -/
def P15831604467513987838.Spec : Prop :=
  ∀ n, P15831604467513987838.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15831604467513987838.correct : P15831604467513987838.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P15831604467513987838.a, A122678.P7367556844513722558.a] [A027941, A027941.P8226647174057246379.a, A000045, A000045.P11838749114346432762.a]

end A122678

/-! ## A122678.P16469788441874136428

`A153388(n)/2-3`
-/

namespace A122678.P16469788441874136428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A153388 n : ℚ) / 2 - 3

end

end A122678.P16469788441874136428

namespace A122678

/-- `A153388(n)/2-3` -/
def P16469788441874136428.Spec : Prop :=
  ∀ n, P16469788441874136428.a n = (A122678 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16469788441874136428.correct : P16469788441874136428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P16469788441874136428.a, A122678.P7367556844513722558.a] [A153388, A153388.P14020568489704575440.a, A001519, A001519.P3024448327137573148.a]

end A122678

/-! ## A122678.P14997462809377210497

`A350919(n+1)-8`
-/

namespace A122678.P14997462809377210497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350919 (n + 1) - 8

end

end A122678.P14997462809377210497

namespace A122678

/-- `A350919(n+1)-8` -/
def P14997462809377210497.Spec : Prop :=
  ∀ n, P14997462809377210497.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14997462809377210497.correct : P14997462809377210497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P14997462809377210497.a, A122678.P7367556844513722558.a] [A350919, A350919.P6695825255205249320.a]

end A122678

/-! ## A122678.P14616515820635701450

`5*A122367(n)-4`
-/

namespace A122678.P14616515820635701450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A122367 n - 4

end

end A122678.P14616515820635701450

namespace A122678

/-- `5*A122367(n)-4` -/
def P14616515820635701450.Spec : Prop :=
  ∀ n, P14616515820635701450.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14616515820635701450.correct : P14616515820635701450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P14616515820635701450.a, A122678.P7367556844513722558.a] [A122367, A122367.P7867433205098725434.a]

end A122678

/-! ## A122678.P15105516982255132448

`A371843(Δ[n²])-3`
-/

namespace A122678.P15105516982255132448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371843 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - 3

end

end A122678.P15105516982255132448

namespace A122678

/-- `A371843(Δ[n²])-3` -/
def P15105516982255132448.Spec : Prop :=
  ∀ n, P15105516982255132448.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15105516982255132448.correct : P15105516982255132448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P15105516982255132448.f1, A122678.P15105516982255132448.a, A122678.P7367556844513722558.a] [A371843, A371843.P2262643794716352472.a, A000045, A000045.P11838749114346432762.a]

end A122678

/-! ## A122678.P14874619893560101452

`∑[record[A203976(n+1)]]`
-/

namespace A122678.P14874619893560101452
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203976 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122678.P14874619893560101452

namespace A122678

/-- `∑[record[A203976(n+1)]]` -/
def P14874619893560101452.Spec : Prop :=
  ∀ n, P14874619893560101452.a n = A122678 (n + 1)

end A122678

/-! ## A122678.P17173971126835941282

`∑[A201157(n+1)]+1`
-/

namespace A122678.P17173971126835941282
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A122678.P17173971126835941282

namespace A122678

/-- `∑[A201157(n+1)]+1` -/
def P17173971126835941282.Spec : Prop :=
  ∀ n, P17173971126835941282.a n = A122678 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17173971126835941282.correct : P17173971126835941282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122678] [A122678.P17173971126835941282.f1, A122678.P17173971126835941282.a, A122678.P7367556844513722558.a] [A201157, A201157.P16464963827805204860.a]

end A122678

/-!
# A122679: Invariant number of internal vertices of n-circum-C_5 H_5 systems.

The programs for A122679, the canonical program `A122679.P4297750469062219506` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122679 has offset 1).

The definition of A122679 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122679.P16595587342160970531

`ogf((5x+5x^2)/(1-4x+4x^2-x^3))`
-/

namespace A122679.P16595587342160970531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 5] [1, -4, 4, -1] n

end

end A122679.P16595587342160970531

namespace A122679

/-- `ogf((5x+5x^2)/(1-4x+4x^2-x^3))` -/
def P16595587342160970531.Spec : Prop :=
  ∀ n, P16595587342160970531.a n = A122679 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16595587342160970531.correct : P16595587342160970531.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122679, Nat.add_sub_cancel, A122679.P16595587342160970531.a, A122679.P4297750469062219506.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A122679

/-! ## A122679.P4297750469062219506

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=0, a(1)=5, a(2)=25`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122679

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P4297750469062219506.Spec : Prop :=
  ∀ n, P4297750469062219506.a n = A122679 (n + 1)

theorem P4297750469062219506.correct : P4297750469062219506.Spec := by
  intro n
  simp only [A122679, Nat.add_sub_cancel]

end A122679

/-! ## A122679.P17822419456021411568

`5*A004146(n)`
-/

namespace A122679.P17822419456021411568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A004146 n

end

end A122679.P17822419456021411568

namespace A122679

/-- `5*A004146(n)` -/
def P17822419456021411568.Spec : Prop :=
  ∀ n, P17822419456021411568.a n = A122679 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17822419456021411568.correct : P17822419456021411568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122679] [A122679.P17822419456021411568.a, A122679.P4297750469062219506.a] [A004146, A004146.P7346826017881566823.a, A000032, A000032.P8352177345629330861.a]

end A122679

/-! ## A122679.P4013320350996701353

`5*(floor((ϕ^n)²)-1)`
-/

namespace A122679.P4013320350996701353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * (⌊(Real.goldenRatio ^ n) ^ 2⌋ - 1)

end

end A122679.P4013320350996701353

namespace A122679

/-- `5*(floor((ϕ^n)²)-1)` -/
def P4013320350996701353.Spec : Prop :=
  ∀ n, P4013320350996701353.a n = A122679 (n + 1)

end A122679

/-! ## A122679.P8746761053739953344

`∑[ogf((5x+5x^2)/(1-3x+x^2))]`
-/

namespace A122679.P8746761053739953344
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5, 5] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122679.P8746761053739953344

namespace A122679

/-- `∑[ogf((5x+5x^2)/(1-3x+x^2))]` -/
def P8746761053739953344.Spec : Prop :=
  ∀ n, P8746761053739953344.a n = A122679 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P8746761053739953344.correct : P8746761053739953344.Spec := by
  sequence_tactic Tactics.keepers_merged [A122679] [A122679.P8746761053739953344.f1, A122679.P8746761053739953344.a, A122679.P4297750469062219506.a] []

end A122679

/-! ## A122679.P14870151297332171172

`xor(2, record[a(n-2)-(a(n-1)+8)])` with `a(0)=2, a(1)=-3, a(2)=2`
-/

namespace A122679.P14870151297332171172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, -3, 2] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A122679.P14870151297332171172

namespace A122679

/-- `xor(2, record[a(n-2)-(a(n-1)+8)])` -/
def P14870151297332171172.Spec : Prop :=
  ∀ n, P14870151297332171172.a n = A122679 (n + 1)

end A122679

/-! ## A122679.P13802962461169852379

`lcm(5, A203976(n)²)`
-/

namespace A122679.P13802962461169852379
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 5 (A203976 n ^ 2)

end

end A122679.P13802962461169852379

namespace A122679

/-- `lcm(5, A203976(n)²)` -/
def P13802962461169852379.Spec : Prop :=
  ∀ n, (P13802962461169852379.a n : ℤ) = A122679 (n + 1)

end A122679

/-! ## A122679.P18124764376014684692

`A280154(2*n)-10`
-/

namespace A122679.P18124764376014684692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280154 (2 * n) - 10

end

end A122679.P18124764376014684692

namespace A122679

/-- `A280154(2*n)-10` -/
def P18124764376014684692.Spec : Prop :=
  ∀ n, P18124764376014684692.a n = A122679 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18124764376014684692.correct : P18124764376014684692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122679] [A122679.P18124764376014684692.a, A122679.P4297750469062219506.a] [A280154, A280154.P2275525319764460113.a, A000032, A000032.P8352177345629330861.a]

end A122679

/-! ## A122679.P155213019301006771

`∑[record[5*A005013(n)]]`
-/

namespace A122679.P155213019301006771
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A005013 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122679.P155213019301006771

namespace A122679

/-- `∑[record[5*A005013(n)]]` -/
def P155213019301006771.Spec : Prop :=
  ∀ n, P155213019301006771.a n = A122679 (n + 1)

end A122679

/-! ## A122679.P6938415230757763629

`∑[2*A201157(n+1)]-A201157(n+1)`
-/

namespace A122679.P6938415230757763629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A201157 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A201157 (n + 1)

end

end A122679.P6938415230757763629

namespace A122679

/-- `∑[2*A201157(n+1)]-A201157(n+1)` -/
def P6938415230757763629.Spec : Prop :=
  ∀ n, P6938415230757763629.a n = A122679 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6938415230757763629.correct : P6938415230757763629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122679] [A122679.P6938415230757763629.f1, A122679.P6938415230757763629.a, A122679.P4297750469062219506.a] [A201157, A201157.P16464963827805204860.a]

end A122679

/-! ## A122679.P1566761149813994347

`A004146(n)+A081070(n)-A004146(n)²`
-/

namespace A122679.P1566761149813994347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004146 n + (A081070 n - A004146 n ^ 2)

end

end A122679.P1566761149813994347

namespace A122679

/-- `A004146(n)+A081070(n)-A004146(n)²` -/
def P1566761149813994347.Spec : Prop :=
  ∀ n, P1566761149813994347.a n = A122679 (n + 1)

end A122679

/-!
# A122680: Number of possible basketball games that end in a tie (n:n). Equivalently, the number of walks on the square lattice from (0,0) to (n,n) where the allowed steps are {(1,0),(2,0),(3,0), (0,1),(0,2),(0,3)}.

The programs for A122680, there is no canonical definition to state claims against.
-/

/-! ## A122680.P10516007166276755981

`A383474(∑[4*n])`
-/

namespace A122680.P10516007166276755981
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383474 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A122680.P10516007166276755981

/-!
# A122681: Sum of the Wiener indices of all trees having n vertices.

The programs for A122681, there is no canonical definition to state claims against.
-/

/-! ## A122681.P10061741596648957643

`A238098(A139806(n))`
-/

namespace A122681.P10061741596648957643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238098 (A139806 n).toNat

end

end A122681.P10061741596648957643

/-! ## A122681.P3912605727356243606

`∑[A378181(A214766(n))]`
-/

namespace A122681.P3912605727356243606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378181 (A214766 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A122681.P3912605727356243606

/-!
# A122682: Total Wiener index of (rooted?) trees on n nodes (see Wagner for precise definition).

The programs for A122682, there is no canonical definition to state claims against.
-/

/-! ## A122682.P5656077778343366487

`A104320(A215463(n+1)+A215422(2*(n+1)))`
-/

namespace A122682.P5656077778343366487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104320 (A215463 (n + 1) + A215422 (2 * (n + 1))).toNat

end

end A122682.P5656077778343366487

/-!
# A122683: Squares with strictly increasing digits.

The programs for A122683, there is no canonical definition to state claims against.
-/

/-! ## A122683.P11093380634381875475

`A060810(n+1)²`
-/

namespace A122683.P11093380634381875475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060810 (n + 1) ^ 2

end

end A122683.P11093380634381875475

/-! ## A122683.P14815654707287631601

`∩[A009993(n+1), n²]`
-/

namespace A122683.P14815654707287631601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009993 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A122683.P14815654707287631601

/-! ## A122683.P6281632597523730927

`record[A060810(A000119(n))²]`
-/

namespace A122683.P6281632597523730927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060810 (A000119 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122683.P6281632597523730927

/-! ## A122683.P6282582934687192092

`record[A060810(A112384(n))²]`
-/

namespace A122683.P6282582934687192092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060810 (A112384 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A122683.P6282582934687192092

/-! ## A122683.P12409528609133784943

`A000290(A060810(comp[28*n]))`
-/

namespace A122683.P12409528609133784943
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  28 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A060810 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A122683.P12409528609133784943

/-!
# A122684: Sum of all Wiener indices of "chemical" trees described by A000602(n).

The programs for A122684, there is no canonical definition to state claims against.
-/

/-! ## A122684.P7360457763964732653

`A006498(2*(n+1))-A307092(A099262(n+2))`
-/

namespace A122684.P7360457763964732653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006498 (2 * (n + 1)) - A307092 (A099262 (n + 2)).toNat

end

end A122684.P7360457763964732653

/-! ## A122684.P12410509398830783764

`A347301(A236002(n))`
-/

namespace A122684.P12410509398830783764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347301 (A236002 n).toNat

end

end A122684.P12410509398830783764

/-!
# A122685: a(n) = n! except that a(2) = -2 and a(2n) = 0 for n > 2.

The programs for A122685, there is no canonical definition to state claims against.
-/

/-! ## A122685.P5728327685083916766

`(xor(1, n-1)²-n)*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A122685.P5728327685083916766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (Int.xor 1 ((n : ℤ) - 1) ^ 2 - (n : ℤ)) * a (n - 2)

end

end A122685.P5728327685083916766

/-! ## A122685.P15404449942766058858

`n!*A141679(A128918(n))`
-/

namespace A122685.P15404449942766058858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A141679 (A128918 n).toNat

end

end A122685.P15404449942766058858

/-! ## A122685.P7958376850332031677

`n!*A240330(A142150(n))`
-/

namespace A122685.P7958376850332031677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A240330 (A142150 n).toNat

end

end A122685.P7958376850332031677

/-! ## A122685.P12167783444881535492

`A000142(n)*A240328(n*(1+(-1)^n)/4)`
-/

namespace A122685.P12167783444881535492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A240328 (SequenceMachineLib.roundAway (((n : ℤ) * (1 + (-1) ^ n) : ℚ) / 4)).toNat

end

end A122685.P12167783444881535492

/-! ## A122685.P14138843200478726876

`A000142(n)*A141679(A128918(n))`
-/

namespace A122685.P14138843200478726876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A141679 (A128918 n).toNat

end

end A122685.P14138843200478726876

/-! ## A122685.P11562613944015432986

`A000142(n)*A240330(A142150(n))`
-/

namespace A122685.P11562613944015432986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A240330 (A142150 n).toNat

end

end A122685.P11562613944015432986

/-! ## A122685.P7372250600414024516

`ceil(1/A067146(n+1))*n!`
-/

namespace A122685.P7372250600414024516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈1 / (A067146 (n + 1) : ℚ)⌉ * (Nat.factorial n : ℤ)

end

end A122685.P7372250600414024516

/-!
# A122686: List of numbers that are not the Wiener index of any tree.

The programs for A122686, there is no canonical definition to state claims against.
-/

/-! ## A122686.P1860548194823577609

`comp[A196051(n+1)]`
-/

namespace A122686.P1860548194823577609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A122686.P1860548194823577609

/-! ## A122686.P2220061253301388020

`eq[char[A196051(n+1)], A002483(n)]`
-/

namespace A122686.P2220061253301388020
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196051 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002483 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A122686.P2220061253301388020

/-! ## A122686.P996770728042972926

`eq[char[A196051(n+1)], A063667(n)]`
-/

namespace A122686.P996770728042972926
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196051 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063667 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A122686.P996770728042972926

/-! ## A122686.P10829119599534279560

`lt[char[A196051(n+1)], 1/A055151(n)]`
-/

namespace A122686.P10829119599534279560
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A196051 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A055151 n : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) < f3 j) n

end

end A122686.P10829119599534279560

/-!
# A122688: Irregular triangle read by rows giving numbers of azulenoid isomers (see Brunvoll et al. for precise definition).

The programs for A122688, there is no canonical definition to state claims against.
-/

/-! ## A122688.P16129703202497970710

`A122689(n+1)-A028310(A122687(n+1))`
-/

namespace A122688.P16129703202497970710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122689 (n + 1) - A028310 (A122687 (n + 1)).toNat

end

end A122688.P16129703202497970710

/-! ## A122688.P15774838657313388120

`A122689(n+1)%A374687(3*n+1)-A122687(n+1)`
-/

namespace A122688.P15774838657313388120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122689 (n + 1)) (A374687 (3 * n + 1)) - A122687 (n + 1)

end

end A122688.P15774838657313388120

/-!
# A122689: Irregular triangle read by rows giving numbers of azulenoid isomers (see Brunvoll et al. for precise definition).

The programs for A122689, there is no canonical definition to state claims against.
-/

/-! ## A122689.P11708325570006624770

`A028310(A122688(n+1)+A122687(n+1))`
-/

namespace A122689.P11708325570006624770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A122688 (n + 1) + A122687 (n + 1)).toNat

end

end A122689.P11708325570006624770

/-!
# A122690: a(n) = 5*a(n-1) + 4*a(n-2) with a(0)=1, a(1)=4.

The programs for A122690, the canonical program `A122690.P1290315161781690604` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122690 has offset 0).

The definition of A122690 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*a(n-1)+4*a(n-2)` (program `A122690.P1290315161781690604`, by `A122690.P1290315161781690604.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A122690.P7766945014778374920

`ogf((1-x)/(1-5x-4x^2))`
-/

namespace A122690.P7766945014778374920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -5, -4] n

end

end A122690.P7766945014778374920

namespace A122690

/-- `ogf((1-x)/(1-5x-4x^2))` -/
def P7766945014778374920.Spec : Prop :=
  ∀ n, P7766945014778374920.a n = A122690 n

/-- Found by the tactic `generating_function`. -/
theorem P7766945014778374920.correct : P7766945014778374920.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A122690, Nat.add_sub_cancel, A122690.P7766945014778374920.a, A122690.P1290315161781690604.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A122690

/-! ## A122690.P1290315161781690604

`5*a(n-1)+4*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122690

/-- `5*a(n-1)+4*a(n-2)` -/
def P1290315161781690604.Spec : Prop :=
  ∀ n, (P1290315161781690604.a n : ℤ) = A122690 n

theorem P1290315161781690604.correct : P1290315161781690604.Spec := by
  intro n
  simp only [A122690]

end A122690

/-! ## A122690.P3339387925169208997

`∑{#}[n, 4^#*A122542(C(n+1, 2)+#)]`
-/

namespace A122690.P3339387925169208997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (4 ^ k : ℤ) * A122542 (Nat.choose (n + 1) 2 + k)

end

end A122690.P3339387925169208997

namespace A122690

/-- `∑{#}[n, 4^#*A122542(C(n+1, 2)+#)]` -/
def P3339387925169208997.Spec : Prop :=
  ∀ n, P3339387925169208997.a n = A122690 n

end A122690

/-! ## A122690.P17346174122845626674

`Δ[∑{#}[floor((n-1)/2), C(n-#-1, #)*4^#*5^(n-2*#-1)]]`
-/

namespace A122690.P17346174122845626674
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ) - 1).toNat k * 4 ^ k : ℚ) * (5 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) - 1 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122690.P17346174122845626674

namespace A122690

/-- `Δ[∑{#}[floor((n-1)/2), C(n-#-1, #)*4^#*5^(n-2*#-1)]]` -/
def P17346174122845626674.Spec : Prop :=
  ∀ n, P17346174122845626674.a n = (A122690 n : ℚ)

end A122690

/-! ## A122690.P1934737993271154487

`Δ[A015537(n)]`
-/

namespace A122690.P1934737993271154487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015537 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122690.P1934737993271154487

namespace A122690

/-- `Δ[A015537(n)]` -/
def P1934737993271154487.Spec : Prop :=
  ∀ n, P1934737993271154487.a n = A122690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1934737993271154487.correct : P1934737993271154487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122690] [A122690.P1934737993271154487.f1, A122690.P1934737993271154487.a, A122690.P1290315161781690604.a] [A015537, A015537.P12543937412631899607.a]

end A122690

/-! ## A122690.P253307967546006954

`A015537(n+1)-A015537(n)`
-/

namespace A122690.P253307967546006954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015537 (n + 1) - A015537 n

end

end A122690.P253307967546006954

namespace A122690

/-- `A015537(n+1)-A015537(n)` -/
def P253307967546006954.Spec : Prop :=
  ∀ n, P253307967546006954.a n = A122690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P253307967546006954.correct : P253307967546006954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122690] [A122690.P253307967546006954.a, A122690.P1290315161781690604.a] [A015537, A015537.P12543937412631899607.a]

end A122690

/-! ## A122690.P14200742689266360257

`A126501(n)-2*A015537(n)`
-/

namespace A122690.P14200742689266360257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126501 n - 2 * A015537 n

end

end A122690.P14200742689266360257

namespace A122690

/-- `A126501(n)-2*A015537(n)` -/
def P14200742689266360257.Spec : Prop :=
  ∀ n, P14200742689266360257.a n = A122690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14200742689266360257.correct : P14200742689266360257.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122690] [A122690.P14200742689266360257.a, A122690.P1290315161781690604.a] [A015537, A015537.P12543937412631899607.a, A126501, A126501.P13747091634572302499.a]

end A122690

/-! ## A122690.P7360955661415703996

`Δ[A106567(n)/4]`
-/

namespace A122690.P7360955661415703996
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106567 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122690.P7360955661415703996

namespace A122690

/-- `Δ[A106567(n)/4]` -/
def P7360955661415703996.Spec : Prop :=
  ∀ n, P7360955661415703996.a n = (A122690 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7360955661415703996.correct : P7360955661415703996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A122690] [A122690.P7360955661415703996.f1, A122690.P7360955661415703996.a, A122690.P1290315161781690604.a] [A106567, A106567.P1381537035312822954.a]

end A122690

/-! ## A122690.P13728952027792219013

`Δ[Δ[A123270(n)/8]]`
-/

namespace A122690.P13728952027792219013
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123270 n : ℚ) / 8

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A122690.P13728952027792219013

namespace A122690

/-- `Δ[Δ[A123270(n)/8]]` -/
def P13728952027792219013.Spec : Prop :=
  ∀ n, P13728952027792219013.a n = (A122690 n : ℚ)

end A122690

/-!
# A122692: Cubeful numbers whose neighbors are also cubeful.

The programs for A122692, the canonical program `A122692.P4977079091436261815` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122692 has offset 1).

The definition of A122692 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122692.P4977079091436261815

`∩[A068140(n+1)+1, A068140(n+1)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A122692

/-- `∩[A068140(n+1)+1, A068140(n+1)]` -/
def P4977079091436261815.Spec : Prop :=
  ∀ n, (P4977079091436261815.a n : ℤ) = A122692 (n + 1)

theorem P4977079091436261815.correct : P4977079091436261815.Spec := by
  intro n
  simp only [A122692, Nat.add_sub_cancel]

end A122692

/-! ## A122692.P3942813706370509280

`A349235(A077739(n+1))+2`
-/

namespace A122692.P3942813706370509280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349235 (A077739 (n + 1)).toNat + 2

end

end A122692.P3942813706370509280

namespace A122692

/-- `A349235(A077739(n+1))+2` -/
def P3942813706370509280.Spec : Prop :=
  ∀ n, P3942813706370509280.a n = A122692 (n + 1)

end A122692

/-! ## A122692.P151651836070112825

`A349235(n+1)+A040000(A000088(n))`
-/

namespace A122692.P151651836070112825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349235 (n + 1) + A040000 (A000088 n).toNat

end

end A122692.P151651836070112825

namespace A122692

/-- `A349235(n+1)+A040000(A000088(n))` -/
def P151651836070112825.Spec : Prop :=
  ∀ n, P151651836070112825.a n = A122692 (n + 1)

end A122692

/-! ## A122692.P9458492037860512186

`A349235(n+1)+A040000(A007097(n))`
-/

namespace A122692.P9458492037860512186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349235 (n + 1) + A040000 (A007097 n).toNat

end

end A122692.P9458492037860512186

namespace A122692

/-- `A349235(n+1)+A040000(A007097(n))` -/
def P9458492037860512186.Spec : Prop :=
  ∀ n, P9458492037860512186.a n = A122692 (n + 1)

end A122692

/-! ## A122692.P12089255842119102668

`A349235(n+1)+A040000(A179973(n))`
-/

namespace A122692.P12089255842119102668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349235 (n + 1) + A040000 (A179973 n).toNat

end

end A122692.P12089255842119102668

namespace A122692

/-- `A349235(n+1)+A040000(A179973(n))` -/
def P12089255842119102668.Spec : Prop :=
  ∀ n, P12089255842119102668.a n = A122692 (n + 1)

end A122692

/-!
# A122693: Bishops on an n X n board (see Robinson paper for details).

The programs for A122693, there is no canonical definition to state claims against.
-/

/-! ## A122693.P12885312075066858712

`ceil(n/2)*∏[(n%2)^n+n]`
-/

namespace A122693.P12885312075066858712
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2) ^ n + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ * ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A122693.P12885312075066858712

/-! ## A122693.P1781443082802845197

`ceil(n/2)*A001900(n)`
-/

namespace A122693.P1781443082802845197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2⌉ * A001900 n

end

end A122693.P1781443082802845197

/-! ## A122693.P12145404877214640035

`∏[(n%2)^n+n]*A110654(n)`
-/

namespace A122693.P12145404877214640035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2) ^ n + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A110654 n

end

end A122693.P12145404877214640035

/-! ## A122693.P17656284852209486722

`A001900(n)*A110654(n)`
-/

namespace A122693.P17656284852209486722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001900 n * A110654 n

end

end A122693.P17656284852209486722

/-! ## A122693.P5236281000193924290

`A001900(n)*A008624(2*n+1)`
-/

namespace A122693.P5236281000193924290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001900 n * A008624 (2 * n + 1)

end

end A122693.P5236281000193924290

/-! ## A122693.P17756327417278990786

`∏[A008619(A053438(n))]*A110654(n)`
-/

namespace A122693.P17756327417278990786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A053438 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A110654 n

end

end A122693.P17756327417278990786

/-! ## A122693.P13546432056070223059

`∏[A065033(A014601(n))]*A110654(n)`
-/

namespace A122693.P13546432056070223059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A014601 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A110654 n

end

end A122693.P13546432056070223059

/-! ## A122693.P349428684672029409

`∏[A065033(4*A110654(n))]*A110654(n)`
-/

namespace A122693.P349428684672029409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (4 * A110654 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A110654 n

end

end A122693.P349428684672029409

/-! ## A122693.P9088698199846590367

`A001900(n)*A008619(n+1)-A001900(n)`
-/

namespace A122693.P9088698199846590367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001900 n * A008619 (n + 1) - A001900 n

end

end A122693.P9088698199846590367

/-! ## A122693.P8692914811767842275

`A081123(n+1)*A274497(n+1)*A081123(n)`
-/

namespace A122693.P8692914811767842275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081123 (n + 1) * A274497 (n + 1) * A081123 n

end

end A122693.P8692914811767842275

/-!
# A122695: Number of edges in the n-th Mycielski graph.

The programs for A122695, the canonical program `A122695.P14785138290885544480` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122695 has offset 0).

The definition of A122695 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A122695.P16758018004231274608

`ogf((x^2-x^3+x^4)/(1-6x+11x^2-6x^3))`
-/

namespace A122695.P16758018004231274608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -1, 1] [1, -6, 11, -6] n

end

end A122695.P16758018004231274608

namespace A122695

/-- `ogf((x^2-x^3+x^4)/(1-6x+11x^2-6x^3))` -/
def P16758018004231274608.Spec : Prop :=
  ∀ n, P16758018004231274608.a n = A122695 n

end A122695

/-! ## A122695.P14785138290885544480

`3*a(n-1)+3*2^(n-3)-1` with `a(0)=0, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A122695

/-- `3*a(n-1)+3*2^(n-3)-1` -/
def P14785138290885544480.Spec : Prop :=
  ∀ n, P14785138290885544480.a n = (A122695 n : ℚ)

end A122695

/-! ## A122695.P13026048714335334413

`A245804(A289207(n))+A124302(n)`
-/

namespace A122695.P13026048714335334413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245804 (A289207 n).toNat + A124302 n

end

end A122695.P13026048714335334413

namespace A122695

/-- `A245804(A289207(n))+A124302(n)` -/
def P13026048714335334413.Spec : Prop :=
  ∀ n, P13026048714335334413.a n = A122695 n

end A122695

/-! ## A122695.P10327977454301385473

`A169651(n)-A007051(A289207(n))`
-/

namespace A122695.P10327977454301385473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169651 n - A007051 (A289207 n).toNat

end

end A122695.P10327977454301385473

namespace A122695

/-- `A169651(n)-A007051(A289207(n))` -/
def P10327977454301385473.Spec : Prop :=
  ∀ n, P10327977454301385473.a n = A122695 n

end A122695

/-! ## A122695.P9254321780801780723

`A000392(n)+Δ[A001047(A289207(n))]`
-/

namespace A122695.P9254321780801780723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (A289207 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 n + (f1 (n + 1) - f1 n)

end

end A122695.P9254321780801780723

namespace A122695

/-- `A000392(n)+Δ[A001047(A289207(n))]` -/
def P9254321780801780723.Spec : Prop :=
  ∀ n, P9254321780801780723.a n = A122695 n

end A122695

/-! ## A122695.P12476663889154281335

`A000392(n+1)-A001047(A289207(n))`
-/

namespace A122695.P12476663889154281335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 1) - A001047 (A289207 n).toNat

end

end A122695.P12476663889154281335

namespace A122695

/-- `A000392(n+1)-A001047(A289207(n))` -/
def P12476663889154281335.Spec : Prop :=
  ∀ n, P12476663889154281335.a n = A122695 n

end A122695

/-! ## A122695.P9343273498227780733

`A000392(n+1)-Δ[A000392(A289207(n+1))]`
-/

namespace A122695.P9343273498227780733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (A289207 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000392 (n + 1) - (f1 (n + 1) - f1 n)

end

end A122695.P9343273498227780733

namespace A122695

/-- `A000392(n+1)-Δ[A000392(A289207(n+1))]` -/
def P9343273498227780733.Spec : Prop :=
  ∀ n, P9343273498227780733.a n = A122695 n

end A122695

/-! ## A122695.P10078238025114674240

`Δ[A169651(n)]-A003462(n)`
-/

namespace A122695.P10078238025114674240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169651 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A003462 n

end

end A122695.P10078238025114674240

namespace A122695

/-- `Δ[A169651(n)]-A003462(n)` -/
def P10078238025114674240.Spec : Prop :=
  ∀ n, P10078238025114674240.a n = A122695 n

end A122695

/-! ## A122695.P14516258307136635804

`A306306(A004275(n))-A052955(A004275(n))`
-/

namespace A122695.P14516258307136635804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306306 (A004275 n).toNat - A052955 (A004275 n).toNat

end

end A122695.P14516258307136635804

namespace A122695

/-- `A306306(A004275(n))-A052955(A004275(n))` -/
def P14516258307136635804.Spec : Prop :=
  ∀ n, P14516258307136635804.a n = A122695 n

end A122695

/-!
# A122696: Primes of the form ((k-1)! + 1)/k.

The programs for A122696, there is no canonical definition to state claims against.
-/

/-! ## A122696.P17869430405758098968

`A157249(A050299(n+1))`
-/

namespace A122696.P17869430405758098968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157249 (A050299 (n + 1)).toNat

end

end A122696.P17869430405758098968

/-!
# A122698: a(1)=a(2)=1 then a(n) = Sum_{d|n, 1<d<n} a(d)*a(n/d).

The programs for A122698, the canonical program `A122698.P18060644383630824103` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A122698 has offset 1).

The definition of A122698 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A122698.P3328125446226850385

`A097331(A123273(n))`
-/

namespace A122698.P3328125446226850385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (A123273 n).toNat

end

end A122698.P3328125446226850385

namespace A122698

/-- `A097331(A123273(n))` -/
def P3328125446226850385.Spec : Prop :=
  ∀ n, P3328125446226850385.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P11760090177978649470

`char[2^n-1]*A069739(A000010(n+1))`
-/

namespace A122698.P11760090177978649470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A069739 (A000010 (n + 1)).toNat

end

end A122698.P11760090177978649470

namespace A122698

/-- `char[2^n-1]*A069739(A000010(n+1))` -/
def P11760090177978649470.Spec : Prop :=
  ∀ n, P11760090177978649470.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P18060644383630824103

`A000108(A014081(n))*A036987(n)`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A122698

/-- `A000108(A014081(n))*A036987(n)` -/
def P18060644383630824103.Spec : Prop :=
  ∀ n, P18060644383630824103.a n = A122698 (n + 1)

theorem P18060644383630824103.correct : P18060644383630824103.Spec := by
  intro n
  simp only [A122698, Nat.add_sub_cancel]

end A122698

/-! ## A122698.P9293306086409812323

`A000108(A050605(n))*A036987(n)`
-/

namespace A122698.P9293306086409812323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A050605 n).toNat * A036987 n

end

end A122698.P9293306086409812323

namespace A122698

/-- `A000108(A050605(n))*A036987(n)` -/
def P9293306086409812323.Spec : Prop :=
  ∀ n, P9293306086409812323.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P995949825160264545

`A036987(n)*A069739(A008619(n))`
-/

namespace A122698.P995949825160264545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A069739 (A008619 n).toNat

end

end A122698.P995949825160264545

namespace A122698

/-- `A036987(n)*A069739(A008619(n))` -/
def P995949825160264545.Spec : Prop :=
  ∀ n, P995949825160264545.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P12012607751717876419

`A000108(A014081(n))*A209229(n+1)`
-/

namespace A122698.P12012607751717876419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A014081 n).toNat * A209229 (n + 1)

end

end A122698.P12012607751717876419

namespace A122698

/-- `A000108(A014081(n))*A209229(n+1)` -/
def P12012607751717876419.Spec : Prop :=
  ∀ n, P12012607751717876419.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P14893687144636540041

`A036987(n)*A088617(A141299(n+1))`
-/

namespace A122698.P14893687144636540041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 n * A088617 (A141299 (n + 1)).toNat

end

end A122698.P14893687144636540041

namespace A122698

/-- `A036987(n)*A088617(A141299(n+1))` -/
def P14893687144636540041.Spec : Prop :=
  ∀ n, P14893687144636540041.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P2652582417437013487

`A000108(∑[A209229(n+3)])*A209229(n+1)`
-/

namespace A122698.P2652582417437013487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209229 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A209229 (n + 1)

end

end A122698.P2652582417437013487

namespace A122698

/-- `A000108(∑[A209229(n+3)])*A209229(n+1)` -/
def P2652582417437013487.Spec : Prop :=
  ∀ n, P2652582417437013487.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P10956277903324386318

`A000108(A023416(n+2))*A036987(n)`
-/

namespace A122698.P10956277903324386318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A023416 (n + 2)).toNat * A036987 n

end

end A122698.P10956277903324386318

namespace A122698

/-- `A000108(A023416(n+2))*A036987(n)` -/
def P10956277903324386318.Spec : Prop :=
  ∀ n, P10956277903324386318.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P9761861084537862060

`A000108(A080791(n+2))*A036987(n)`
-/

namespace A122698.P9761861084537862060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000108 (A080791 (n + 2)).toNat * A036987 n

end

end A122698.P9761861084537862060

namespace A122698

/-- `A000108(A080791(n+2))*A036987(n)` -/
def P9761861084537862060.Spec : Prop :=
  ∀ n, P9761861084537862060.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P8178668429132792437

`Δ[ceil(log2(n+1))]*A246596(3*n+1)`
-/

namespace A122698.P8178668429132792437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (n + 1 : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A246596 (3 * n + 1)

end

end A122698.P8178668429132792437

namespace A122698

/-- `Δ[ceil(log2(n+1))]*A246596(3*n+1)` -/
def P8178668429132792437.Spec : Prop :=
  ∀ n, P8178668429132792437.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P11480632165113404665

`A097331(A111982(n))`
-/

namespace A122698.P11480632165113404665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097331 (A111982 n).toNat

end

end A122698.P11480632165113404665

namespace A122698

/-- `A097331(A111982(n))` -/
def P11480632165113404665.Spec : Prop :=
  ∀ n, P11480632165113404665.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P18368826265822283955

`A053121(C(A111982(n), 2))`
-/

namespace A122698.P18368826265822283955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053121 (Nat.choose (A111982 n).toNat 2)

end

end A122698.P18368826265822283955

namespace A122698

/-- `A053121(C(A111982(n), 2))` -/
def P18368826265822283955.Spec : Prop :=
  ∀ n, P18368826265822283955.a n = A122698 (n + 1)

end A122698

/-! ## A122698.P9778416850689630705

`A197432(lcm(A001316(n+1)%4, A026741(n+1)))`
-/

namespace A122698.P9778416850689630705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197432 (Int.lcm (Int.tmod (A001316 (n + 1)) 4) (A026741 (n + 1)))

end

end A122698.P9778416850689630705

namespace A122698

/-- `A197432(lcm(A001316(n+1)%4, A026741(n+1)))` -/
def P9778416850689630705.Spec : Prop :=
  ∀ n, P9778416850689630705.a n = A122698 (n + 1)

end A122698

/-!
# A122699: Least integer that can be written as a sum of 3 squares in n nontrivial ways (ignoring order and signs).

The programs for A122699, there is no canonical definition to state claims against.
-/

/-! ## A122699.P766539379677586692

`A124970(n)-char[1]`
-/

namespace A122699.P766539379677586692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124970 n - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A122699.P766539379677586692

/-! ## A122699.P10292803522671144946

`A159075(n)+A124970(n)`
-/

namespace A122699.P10292803522671144946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n + A124970 n

end

end A122699.P10292803522671144946

/-! ## A122699.P15109167533449327640

`A060576(n)*A124970(n)`
-/

namespace A122699.P15109167533449327640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060576 n * A124970 n

end

end A122699.P15109167533449327640

/-! ## A122699.P5937595962213709594

`A124970(n)%A075151(n)`
-/

namespace A122699.P5937595962213709594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A124970 n) (A075151 n)

end

end A122699.P5937595962213709594

/-! ## A122699.P6999350142853026827

`lcm(A105812(n), A124970(n))`
-/

namespace A122699.P6999350142853026827
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A105812 n) (A124970 n)

end

end A122699.P6999350142853026827

/-! ## A122699.P9916615035513263851

`xor(A063524(n), A124970(n))`
-/

namespace A122699.P9916615035513263851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A063524 n) (A124970 n)

end

end A122699.P9916615035513263851

/-! ## A122699.P16046699155215217476

`xor(A124970(n), A178333(n))`
-/

namespace A122699.P16046699155215217476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A124970 n) (A178333 n)

end

end A122699.P16046699155215217476

/-! ## A122699.P14505024251095298751

`char[A014085(n)]*A124970(n)`
-/

namespace A122699.P14505024251095298751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014085 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A124970 n

end

end A122699.P14505024251095298751

/-! ## A122699.P14579464687704638566

`char[A018837(n)]*A124970(n)`
-/

namespace A122699.P14579464687704638566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018837 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A124970 n

end

end A122699.P14579464687704638566

/-! ## A122699.P17930500777092077610

`char[A099801(n)]*A124970(n)`
-/

namespace A122699.P17930500777092077610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099801 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A124970 n

end

end A122699.P17930500777092077610

/-! ## A122699.P7816166499439404830

`xor(char[A016760(n)], A124970(n))`
-/

namespace A122699.P7816166499439404830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016760 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A124970 n)

end

end A122699.P7816166499439404830

/-! ## A122699.P10635756671180600805

`xor(char[A017080(n)], A124970(n))`
-/

namespace A122699.P10635756671180600805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017080 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A124970 n)

end

end A122699.P10635756671180600805

/-! ## A122699.P2432992193425768536

`xor(char[A017282(n)], A124970(n))`
-/

namespace A122699.P2432992193425768536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017282 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A124970 n)

end

end A122699.P2432992193425768536

/-! ## A122699.P1993361298580091435

`xor(char[A022524(n)], A124970(n))`
-/

namespace A122699.P1993361298580091435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022524 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A124970 n)

end

end A122699.P1993361298580091435

/-! ## A122699.P4279725999900504146

`xor(char[A024015(n)], A124970(n))`
-/

namespace A122699.P4279725999900504146
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024015 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A124970 n)

end

end A122699.P4279725999900504146

/-! ## A122699.P12754217138993894649

`xor(char[A076338(n)], A124970(n))`
-/

namespace A122699.P12754217138993894649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076338 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A124970 n)

end

end A122699.P12754217138993894649

/-! ## A122699.P10585323483638891582

`xor(A000212(C(2, n)), A124970(n))`
-/

namespace A122699.P10585323483638891582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000212 (Nat.choose 2 n)) (A124970 n)

end

end A122699.P10585323483638891582

/-! ## A122699.P6387433850201701767

`xor(A002620(C(2, n)), A124970(n))`
-/

namespace A122699.P6387433850201701767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002620 (Nat.choose 2 n)) (A124970 n)

end

end A122699.P6387433850201701767

/-! ## A122699.P6470484364064820185

`xor(A000007(abs(1-n)), A124970(n))`
-/

namespace A122699.P6470484364064820185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A000007 |1 - (n : ℤ)|.toNat) (A124970 n)

end

end A122699.P6470484364064820185

/-! ## A122699.P11213135729321866353

`floor(A124970(n)/A014963(∑[n+1]))`
-/

namespace A122699.P11213135729321866353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A124970 n : ℚ) / (A014963 (∑ j ∈ Finset.range (n + 1), f1 j) : ℚ)⌋

end

end A122699.P11213135729321866353

