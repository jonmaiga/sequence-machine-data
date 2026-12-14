import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C017
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C041
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C009
import Seq.B001.C011
import Seq.B002.C003
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B004.C001
import Seq.B004.C002
import Seq.B006.C001
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C006
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import SequenceMachineLib.Triangle

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A388129: a(n) = Sum_{k=0..n} 2^(n-k) * binomial(n,k) * binomial(2*n+1,k).

The programs for A388129, the canonical program `A388129.P9130109399277154279` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388129 has offset 0).

The definition of A388129 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A388129.anchor (n : ℕ) : (A388129 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (2 * n + 1) k : ℚ)` in `Proof.A388.A388129`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A388129.P2958954449087627714

`∑{#}[n, C(n, #)*C(2*n+#+1, #)]`
-/

namespace A388129.P2958954449087627714
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (2 * n + k + 1) k

end

end A388129.P2958954449087627714

namespace A388129

/-- `∑{#}[n, C(n, #)*C(2*n+#+1, #)]` -/
def P2958954449087627714.Spec : Prop :=
  ∀ n, (P2958954449087627714.a n : ℤ) = A388129 n

end A388129

/-! ## A388129.P9130109399277154279

`∑{#}[n, 2^(n-#)*C(n, #)*C(2*n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388129

/-- `∑{#}[n, 2^(n-#)*C(n, #)*C(2*n+1, #)]` -/
def P9130109399277154279.Spec : Prop :=
  ∀ n, P9130109399277154279.a n = (A388129 n : ℚ)

end A388129

/-! ## A388129.P16202956070886089716

`A249975(Δ[n²])/4`
-/

namespace A388129.P16202956070886089716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A249975 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 4

end

end A388129.P16202956070886089716

namespace A388129

/-- `A249975(Δ[n²])/4` -/
def P16202956070886089716.Spec : Prop :=
  ∀ n, P16202956070886089716.a n = (A388129 n : ℚ)

end A388129

/-! ## A388129.P12523288855593028447

`A208752(1+∑[4*n])`
-/

namespace A388129.P12523288855593028447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208752 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A388129.P12523288855593028447

namespace A388129

/-- `A208752(1+∑[4*n])` -/
def P12523288855593028447.Spec : Prop :=
  ∀ n, P12523288855593028447.a n = A388129 n

end A388129

/-! ## A388129.P12843813722157545749

`A049600(A022266(n+1))`
-/

namespace A388129.P12843813722157545749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049600 (A022266 (n + 1)).toNat

end

end A388129.P12843813722157545749

namespace A388129

/-- `A049600(A022266(n+1))` -/
def P12843813722157545749.Spec : Prop :=
  ∀ n, P12843813722157545749.a n = A388129 n

end A388129

/-!
# A388130: a(n) = Sum_{k=0..n} 2^(n-k) * binomial(n,k) * binomial(3*n+1,k).

The programs for A388130, the canonical program `A388130.P7323910295830145876` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388130 has offset 0).

The definition of A388130 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A388130.anchor (n : ℕ) : (A388130 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (3 * n + 1) k : ℚ)` in `Proof.A388.A388130`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A388130.P14949353521039268582

`∑{#}[n, C(n, #)*C(3*n+#+1, #)]`
-/

namespace A388130.P14949353521039268582
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (3 * n + k + 1) k

end

end A388130.P14949353521039268582

namespace A388130

/-- `∑{#}[n, C(n, #)*C(3*n+#+1, #)]` -/
def P14949353521039268582.Spec : Prop :=
  ∀ n, (P14949353521039268582.a n : ℤ) = A388130 n

end A388130

/-! ## A388130.P7323910295830145876

`∑{#}[n, 2^(n-#)*C(n, #)*C(3*n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388130

/-- `∑{#}[n, 2^(n-#)*C(n, #)*C(3*n+1, #)]` -/
def P7323910295830145876.Spec : Prop :=
  ∀ n, P7323910295830145876.a n = (A388130 n : ℚ)

end A388130

/-! ## A388130.P15198616097257723160

`A208341(A194268(n))`
-/

namespace A388130.P15198616097257723160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208341 (A194268 n).toNat

end

end A388130.P15198616097257723160

namespace A388130

/-- `A208341(A194268(n))` -/
def P15198616097257723160.Spec : Prop :=
  ∀ n, P15198616097257723160.a n = A388130 n

end A388130

/-! ## A388130.P825310028667316162

`A055587(A139273(n+1))`
-/

namespace A388130.P825310028667316162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055587 (A139273 (n + 1)).toNat

end

end A388130.P825310028667316162

namespace A388130

/-- `A055587(A139273(n+1))` -/
def P825310028667316162.Spec : Prop :=
  ∀ n, P825310028667316162.a n = A388130 n

end A388130

/-! ## A388130.P10627509374741734653

`A106195(A125201(n+1))`
-/

namespace A388130.P10627509374741734653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106195 (A125201 (n + 1)).toNat

end

end A388130.P10627509374741734653

namespace A388130

/-- `A106195(A125201(n+1))` -/
def P10627509374741734653.Spec : Prop :=
  ∀ n, P10627509374741734653.a n = A388130 n

end A388130

/-!
# A388131: a(n) = Sum_{k=0..n} 2^(n-k) * binomial(n,k) * binomial(4*n+1,k).

The programs for A388131, the canonical program `A388131.P17534468521906190649` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388131 has offset 0).

The definition of A388131 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A388131.anchor (n : ℕ) : (A388131 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (4 * n + 1) k : ℚ)` in `Proof.A388.A388131`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A388131.P17130690383877288495

`∑{#}[n, C(n, #)*C(4*n+#+1, #)]`
-/

namespace A388131.P17130690383877288495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (4 * n + k + 1) k

end

end A388131.P17130690383877288495

namespace A388131

/-- `∑{#}[n, C(n, #)*C(4*n+#+1, #)]` -/
def P17130690383877288495.Spec : Prop :=
  ∀ n, (P17130690383877288495.a n : ℤ) = A388131 n

end A388131

/-! ## A388131.P17534468521906190649

`∑{#}[n, 2^(n-#)*C(n, #)*C(4*n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388131

/-- `∑{#}[n, 2^(n-#)*C(n, #)*C(4*n+1, #)]` -/
def P17534468521906190649.Spec : Prop :=
  ∀ n, P17534468521906190649.a n = (A388131 n : ℚ)

end A388131

/-! ## A388131.P10125956846364836132

`A049600(A262221(n)+n+3)`
-/

namespace A388131.P10125956846364836132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049600 (A262221 n + (n : ℤ) + 3).toNat

end

end A388131.P10125956846364836132

namespace A388131

/-- `A049600(A262221(n)+n+3)` -/
def P10125956846364836132.Spec : Prop :=
  ∀ n, P10125956846364836132.a n = A388131 n

end A388131

/-!
# A388133: a(n) = Sum_{k=0..n} 3^(n-k) * binomial(n,k) * binomial(2*n+1,k).

The programs for A388133, the canonical program `A388133.P238239063052381144` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388133 has offset 0).

The definition of A388133 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A388133.anchor (n : ℕ) : (A388133 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (2 * n + 1) k : ℚ)` in `Proof.A388.A388133`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A388133.P238239063052381144

`∑{#}[n, 3^(n-#)*C(n, #)*C(2*n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388133

/-- `∑{#}[n, 3^(n-#)*C(n, #)*C(2*n+1, #)]` -/
def P238239063052381144.Spec : Prop :=
  ∀ n, P238239063052381144.a n = (A388133 n : ℚ)

end A388133

/-!
# A388134: a(n) = Sum_{k=0..n} 3^(n-k) * binomial(n,k) * binomial(3*n+1,k).

The programs for A388134, the canonical program `A388134.P7714296253048088547` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388134 has offset 0).

The definition of A388134 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A388134.anchor (n : ℕ) : (A388134 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (3 * n + 1) k : ℚ)` in `Proof.A388.A388134`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A388134.P7714296253048088547

`∑{#}[n, 3^(n-#)*C(n, #)*C(3*n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388134

/-- `∑{#}[n, 3^(n-#)*C(n, #)*C(3*n+1, #)]` -/
def P7714296253048088547.Spec : Prop :=
  ∀ n, P7714296253048088547.a n = (A388134 n : ℚ)

end A388134

/-!
# A388135: a(n) = Sum_{k=0..n} 3^(n-k) * binomial(n,k) * binomial(4*n+1,k).

The programs for A388135, the canonical program `A388135.P15919631150445622408` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388135 has offset 0).

The definition of A388135 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A388135.anchor (n : ℕ) : (A388135 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (4 * n + 1) k : ℚ)` in `Proof.A388.A388135`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A388135.P15919631150445622408

`∑{#}[n, 3^(n-#)*C(n, #)*C(4*n+1, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388135

/-- `∑{#}[n, 3^(n-#)*C(n, #)*C(4*n+1, #)]` -/
def P15919631150445622408.Spec : Prop :=
  ∀ n, P15919631150445622408.a n = (A388135 n : ℚ)

end A388135

/-!
# A388136: Total number of cycles in all heapable permutations of length n.

The programs for A388136, there is no canonical definition to state claims against.
-/

/-! ## A388136.P2742491050719825696

`∑[A376957(A124348(n+1))]`
-/

namespace A388136.P2742491050719825696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376957 (A124348 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A388136.P2742491050719825696

/-! ## A388136.P9349654157777968768

`A342517(∑[n²])+n`
-/

namespace A388136.P9349654157777968768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342517 (∑ j ∈ Finset.range (n + 1), f1 j) + (n : ℤ)

end

end A388136.P9349654157777968768

/-!
# A388137: a(n) = position of first even digit of 2^n, starting from left, or 0 if no even digit exists.

The programs for A388137, there is no canonical definition to state claims against.
-/

/-! ## A388137.P2936504110807094942

`A367627(A276032(n+1))`
-/

namespace A388137.P2936504110807094942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367627 (A276032 (n + 1)).toNat

end

end A388137.P2936504110807094942

/-! ## A388137.P10249924541333247076

`A001221(or(A056807(n+1), A126073(n+1)))`
-/

namespace A388137.P10249924541333247076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Int.lor (A056807 (n + 1)) (A126073 (n + 1))).toNat

end

end A388137.P10249924541333247076

/-! ## A388137.P16507335797310474129

`A328194(A374055(n+1))`
-/

namespace A388137.P16507335797310474129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328194 (A374055 (n + 1)).toNat

end

end A388137.P16507335797310474129

/-! ## A388137.P7503215367752383419

`A165092(n*A059618(n)-col(n))`
-/

namespace A388137.P7503215367752383419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165092 ((n : ℤ) * A059618 n - (SequenceMachineLib.triCol n : ℤ)).toNat

end

end A388137.P7503215367752383419

/-! ## A388137.P15659436325889751469

`A241918(A241912(A241912(A242418(A242418(n+1)))))`
-/

namespace A388137.P15659436325889751469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241918 (A241912 (A241912 (A242418 (A242418 (n + 1)).toNat).toNat).toNat).toNat

end

end A388137.P15659436325889751469

/-!
# A388138: Total number of inversions in all heapable permutations of length n.

The programs for A388138, there is no canonical definition to state claims against.
-/

/-! ## A388138.P4144448237276848423

`A333526(A148354(n))`
-/

namespace A388138.P4144448237276848423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333526 (A148354 n).toNat

end

end A388138.P4144448237276848423

/-! ## A388138.P12536524304552649099

`∑[A111852(A069271(n))]`
-/

namespace A388138.P12536524304552649099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111852 (A069271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A388138.P12536524304552649099

/-!
# A388139: Total number of fixed points in all heapable permutations of length n.

The programs for A388139, there is no canonical definition to state claims against.
-/

/-! ## A388139.P1447355741799392652

`A219642(A000110(n)*A024490(n+2))`
-/

namespace A388139.P1447355741799392652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219642 (A000110 n * A024490 (n + 2)).toNat

end

end A388139.P1447355741799392652

/-! ## A388139.P4862080820021132942

`A026834(A151142(n))`
-/

namespace A388139.P4862080820021132942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (A151142 n).toNat

end

end A388139.P4862080820021132942

/-!
# A388140: Number of axis-aligned 2 X 2 squares in the 3D projection of a 3n-dimensional hypercube with side length 2.

The programs for A388140, the canonical program `A388140.P16253514462590538591` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A388140 has offset 1).

The definition of A388140 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A388140.P18082594619575597160

`ogf((6+24x)/(1-14x+56x^2-64x^3))`
-/

namespace A388140.P18082594619575597160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 24] [1, -14, 56, -64] n

end

end A388140.P18082594619575597160

namespace A388140

/-- `ogf((6+24x)/(1-14x+56x^2-64x^3))` -/
def P18082594619575597160.Spec : Prop :=
  ∀ n, P18082594619575597160.a n = A388140 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18082594619575597160.correct : P18082594619575597160.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A388140, Nat.add_sub_cancel, A388140.P18082594619575597160.a, A388140.P16253514462590538591.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A388140

/-! ## A388140.P16253514462590538591

`3*2^(n+1)*(2^(n+1)-1)²`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A388140

/-- `3*2^(n+1)*(2^(n+1)-1)²` -/
def P16253514462590538591.Spec : Prop :=
  ∀ n, P16253514462590538591.a n = A388140 (n + 1)

theorem P16253514462590538591.correct : P16253514462590538591.Spec := by
  intro n
  simp only [A388140, Nat.add_sub_cancel]

end A388140

/-! ## A388140.P18213478227319701550

`A270205(2^(n+1))`
-/

namespace A388140.P18213478227319701550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270205 (2 ^ (n + 1))

end

end A388140.P18213478227319701550

namespace A388140

/-- `A270205(2^(n+1))` -/
def P18213478227319701550.Spec : Prop :=
  ∀ n, P18213478227319701550.a n = A388140 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P18213478227319701550.correct : P18213478227319701550.Spec := by
  intro n
  simp only [A388140, Nat.add_sub_cancel, A388140.P18213478227319701550.a, A388140.P16253514462590538591.a, A270205, A270205.P4965580866994252023.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A388140

/-! ## A388140.P7482536730460549139

`lcm(A091629(n+1), A127509(n+1))`
-/

namespace A388140.P7482536730460549139
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A091629 (n + 1)) (A127509 (n + 1))

end

end A388140.P7482536730460549139

namespace A388140

/-- `lcm(A091629(n+1), A127509(n+1))` -/
def P7482536730460549139.Spec : Prop :=
  ∀ n, (P7482536730460549139.a n : ℤ) = A388140 (n + 1)

end A388140

/-! ## A388140.P10171343579310714779

`A213393(A033484(n))`
-/

namespace A388140.P10171343579310714779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213393 (A033484 n).toNat

end

end A388140.P10171343579310714779

namespace A388140

/-- `A213393(A033484(n))` -/
def P10171343579310714779.Spec : Prop :=
  ∀ n, P10171343579310714779.a n = A388140 (n + 1)

end A388140

/-!
# A388143: Array read by descending antidiagonals: T(n,k) is the number of k element sets of distinct integer sided strict rectangles that fill an n X n square, n >= 3, k >= 2.

The programs for A388143, there is no canonical definition to state claims against.
-/

/-! ## A388143.P844768083330461064

`A277822(A122848(n)*A224076(3*n+4))`
-/

namespace A388143.P844768083330461064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277822 (A122848 n * A224076 (3 * n + 4)).toNat

end

end A388143.P844768083330461064

/-! ## A388143.P10378880644993871828

`A000120(C(A211910(n+1), A191228(n+1)))`
-/

namespace A388143.P10378880644993871828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose (A211910 (n + 1)).toNat (A191228 (n + 1)).toNat)

end

end A388143.P10378880644993871828

/-! ## A388143.P14575800004000558132

`A001221(C(A325356(3*n+4), A122848(n)))`
-/

namespace A388143.P14575800004000558132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (Nat.choose (A325356 (3 * n + 4)).toNat (A122848 n).toNat)

end

end A388143.P14575800004000558132

/-! ## A388143.P6056660724964419038

`A001222(A321862(3*n+2)^A389255(n+1))`
-/

namespace A388143.P6056660724964419038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (SequenceMachineLib.roundAway ((A321862 (3 * n + 2) : ℚ) ^ (A389255 (n + 1) : ℤ))).toNat

end

end A388143.P6056660724964419038

/-! ## A388143.P8168407443086932556

`A033461(A000081(n))%A029635(n)*A001511(n+1)`
-/

namespace A388143.P8168407443086932556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A033461 (A000081 n).toNat) (A029635 n) * A001511 (n + 1)

end

end A388143.P8168407443086932556

/-!
# A388144: Powerful numbers (A061862) representable as a sum of nonnegative powers of their digits in a unique way.

The programs for A388144, there is no canonical definition to state claims against.
-/

/-! ## A388144.P2774625401881406047

`A048197(A342810(n+2))`
-/

namespace A388144.P2774625401881406047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048197 (A342810 (n + 2)).toNat

end

end A388144.P2774625401881406047

/-! ## A388144.P14775486782152091398

`A277061(A299690(A064702(n+2)))`
-/

namespace A388144.P14775486782152091398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277061 (A299690 (A064702 (n + 2)).toNat).toNat

end

end A388144.P14775486782152091398

/-!
# A388145: Numbers k such that 3^k + 2 has at least one divisor of the form 3^m + 2 with 1 <= m < k.

The programs for A388145, there is no canonical definition to state claims against.
-/

/-! ## A388145.P10938634299835048303

`lt[A255923(A106621(n+3)), A321453(2*(n+2))]`
-/

namespace A388145.P10938634299835048303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255923 (A106621 (n + 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321453 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A388145.P10938634299835048303

/-!
# A388149: Number of partial permutations of [2n] that have exactly n cycles.

The programs for A388149, there is no canonical definition to state claims against.
-/

/-! ## A388149.P17940064532328038166

`A216294(C(2*n+1, 2)+n)`
-/

namespace A388149.P17940064532328038166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216294 (Nat.choose (2 * n + 1) 2 + n)

end

end A388149.P17940064532328038166

/-! ## A388149.P15498650638096142321

`A216294(∑[4*n])`
-/

namespace A388149.P15498650638096142321
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216294 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A388149.P15498650638096142321

/-! ## A388149.P16285938715964751702

`A216294(A106232(n+1))%A000142(3*n+2)`
-/

namespace A388149.P16285938715964751702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A216294 (A106232 (n + 1)).toNat) (A000142 (3 * n + 2))

end

end A388149.P16285938715964751702

