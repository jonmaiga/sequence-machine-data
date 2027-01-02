import SequenceMachineLib
import SequenceMachineLib.Triangle

/-!
# Canonical definitions

Each definition is given by its canonical program and only uses definitions written before it.
-/

/-! ## A392331.P6151116667762879899

`3^n*(4*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392331.P6151116667762879899
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n * (4 * n + 1)

end

end A392331.P6151116667762879899

noncomputable section

/-- A392331: a(n) = 3^n*(4*n+1).

Offset 0, canonical program `A392331.P6151116667762879899`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(4*n+1)` (program `A392331.P6151116667762879899`, by `A392331.P6151116667762879899.correct`). Lean does not check the parsing of the name. -/
def A392331 (n : ℕ) : ℤ :=
  (A392331.P6151116667762879899.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(4*n+1)` (program `A392331.P6151116667762879899`, by `A392331.P6151116667762879899.correct`). Lean does not check the parsing of the name. -/
def A392331.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392334.P11732313417423934299

`ogf((1+x+6x^3-x^4+x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A392334.P11732313417423934299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 6, -1, 1] [1, 0, -3, 0, 3, 0, -1] n

end

end A392334.P11732313417423934299

noncomputable section

/-- A392334: a(2*n) = 2*n+1, a(2*n+1) = (2*n+1)^2.

Offset 0, canonical program `A392334.P11732313417423934299`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392334 (n : ℕ) : ℤ :=
  A392334.P11732313417423934299.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392334.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392336.P8704834034968667777

`3*a(n-1)+8*a(n-2)+4*a(n-3)` with `a(0)=3, a(1)=25, a(2)=111`
-/

namespace A392336.P8704834034968667777
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 25, 111] fun n a =>
  3 * a (n - 1) + 8 * a (n - 2) + 4 * a (n - 3)

end

end A392336.P8704834034968667777

noncomputable section

/-- A392336: Number of maximal matchings in the n-necklace graph.

Offset 1, canonical program `A392336.P8704834034968667777`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392336 (n : ℕ) : ℤ :=
  (A392336.P8704834034968667777.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392336.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392346.P7367142588368345697

`ogf((1+2x-5x^2+4x^3+4x^4-2x^5-2x^6+2x^7)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A392346.P7367142588368345697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -5, 4, 4, -2, -2, 2] [1, -1, -2, 2, 1, -1] n

end

end A392346.P7367142588368345697

noncomputable section

/-- A392346: The smallest k >= 0 that can be represented as a linear combination of 1, 2, ..., n with coefficients +-1 and that cannot be represented using 1, 2, ..., m with 1<=m<n.

Offset 1, canonical program `A392346.P7367142588368345697`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392346 (n : ℕ) : ℤ :=
  A392346.P7367142588368345697.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392346.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392349.P4367967415769594739

`∑{#}[floor(3*n/8), C(3*n-7*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392349.P4367967415769594739
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 8⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (7 * k : ℤ)).toNat k

end

end A392349.P4367967415769594739

noncomputable section

/-- A392349: a(n) = Sum_{k=0..floor(3*n/8)} binomial(3*n-7*k,k).

Offset 0, canonical program `A392349.P4367967415769594739`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/8), C(3*n-7*#, #)]` (program `A392349.P4367967415769594739`, by `A392349.P4367967415769594739.correct`). Lean does not check the parsing of the name. -/
def A392349 (n : ℕ) : ℤ :=
  (A392349.P4367967415769594739.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/8), C(3*n-7*#, #)]` (program `A392349.P4367967415769594739`, by `A392349.P4367967415769594739.correct`). Lean does not check the parsing of the name. -/
def A392349.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392350.P3364913799169666414

`∑{#}[floor(3*n/11), C(3*n-10*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392350.P3364913799169666414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 11⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (10 * k : ℤ)).toNat k

end

end A392350.P3364913799169666414

noncomputable section

/-- A392350: a(n) = Sum_{k=0..floor(3*n/11)} binomial(3*n-10*k,k).

Offset 0, canonical program `A392350.P3364913799169666414`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/11), C(3*n-10*#, #)]` (program `A392350.P3364913799169666414`, by `A392350.P3364913799169666414.correct`). Lean does not check the parsing of the name. -/
def A392350 (n : ℕ) : ℤ :=
  (A392350.P3364913799169666414.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/11), C(3*n-10*#, #)]` (program `A392350.P3364913799169666414`, by `A392350.P3364913799169666414.correct`). Lean does not check the parsing of the name. -/
def A392350.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392351.P12068563116020304135

`∑{#}[floor(3*n/14), C(3*n-13*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392351.P12068563116020304135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 14⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (13 * k : ℤ)).toNat k

end

end A392351.P12068563116020304135

noncomputable section

/-- A392351: a(n) = Sum_{k=0..floor(3*n/14)} binomial(3*n-13*k,k).

Offset 0, canonical program `A392351.P12068563116020304135`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/14), C(3*n-13*#, #)]` (program `A392351.P12068563116020304135`, by `A392351.P12068563116020304135.correct`). Lean does not check the parsing of the name. -/
def A392351 (n : ℕ) : ℤ :=
  (A392351.P12068563116020304135.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/14), C(3*n-13*#, #)]` (program `A392351.P12068563116020304135`, by `A392351.P12068563116020304135.correct`). Lean does not check the parsing of the name. -/
def A392351.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392352.P6136439248883708024

`∑{#}[floor(3*n/17), C(3*n-16*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392352.P6136439248883708024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 17⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((3 * n : ℤ) - (16 * k : ℤ)).toNat k

end

end A392352.P6136439248883708024

noncomputable section

/-- A392352: a(n) = Sum_{k=0..floor(3*n/17)} binomial(3*n-16*k,k).

Offset 0, canonical program `A392352.P6136439248883708024`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/17), C(3*n-16*#, #)]` (program `A392352.P6136439248883708024`, by `A392352.P6136439248883708024.correct`). Lean does not check the parsing of the name. -/
def A392352 (n : ℕ) : ℤ :=
  (A392352.P6136439248883708024.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/17), C(3*n-16*#, #)]` (program `A392352.P6136439248883708024`, by `A392352.P6136439248883708024.correct`). Lean does not check the parsing of the name. -/
def A392352.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392355.P5144368283642145707

`∑{#}[floor(4*n/7), C(#, 4*n-7*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392355.P5144368283642145707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 * n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose k ((4 * n : ℤ) - (7 * k : ℤ)).toNat

end

end A392355.P5144368283642145707

noncomputable section

/-- A392355: a(n) = Sum_{k=0..floor(4*n/7)} binomial(k,4*n-7*k).

Offset 0, canonical program `A392355.P5144368283642145707`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(4*n/7), C(#, 4*n-7*#)]` (program `A392355.P5144368283642145707`, by `A392355.P5144368283642145707.correct`). Lean does not check the parsing of the name. -/
def A392355 (n : ℕ) : ℤ :=
  (A392355.P5144368283642145707.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(4*n/7), C(#, 4*n-7*#)]` (program `A392355.P5144368283642145707`, by `A392355.P5144368283642145707.correct`). Lean does not check the parsing of the name. -/
def A392355.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392356.P11305592085329499730

`∑{#}[floor(5*n/9), C(#, 5*n-9*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392356.P11305592085329499730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 * n : ℚ) / 9⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose k ((5 * n : ℤ) - (9 * k : ℤ)).toNat

end

end A392356.P11305592085329499730

noncomputable section

/-- A392356: a(n) = Sum_{k=0..floor(5*n/9)} binomial(k,5*n-9*k).

Offset 0, canonical program `A392356.P11305592085329499730`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(5*n/9), C(#, 5*n-9*#)]` (program `A392356.P11305592085329499730`, by `A392356.P11305592085329499730.correct`). Lean does not check the parsing of the name. -/
def A392356 (n : ℕ) : ℤ :=
  (A392356.P11305592085329499730.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(5*n/9), C(#, 5*n-9*#)]` (program `A392356.P11305592085329499730`, by `A392356.P11305592085329499730.correct`). Lean does not check the parsing of the name. -/
def A392356.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392398.P3440964976944741598

`∑{#}[floor(2*n/7), C(2*n-5*#, 2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392398.P3440964976944741598
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (5 * k : ℤ)).toNat (2 * k)

end

end A392398.P3440964976944741598

noncomputable section

/-- A392398: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*n-5*k,2*k).

Offset 0, canonical program `A392398.P3440964976944741598`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*n-5*#, 2*#)]` (program `A392398.P3440964976944741598`, by `A392398.P3440964976944741598.correct`). Lean does not check the parsing of the name. -/
def A392398 (n : ℕ) : ℤ :=
  (A392398.P3440964976944741598.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*n-5*#, 2*#)]` (program `A392398.P3440964976944741598`, by `A392398.P3440964976944741598.correct`). Lean does not check the parsing of the name. -/
def A392398.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392399.P10272343163474577299

`∑{#}[floor(2*n/9), C(2*n-7*#, 2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392399.P10272343163474577299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 9⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (7 * k : ℤ)).toNat (2 * k)

end

end A392399.P10272343163474577299

noncomputable section

/-- A392399: a(n) = Sum_{k=0..floor(2*n/9)} binomial(2*n-7*k,2*k).

Offset 0, canonical program `A392399.P10272343163474577299`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/9), C(2*n-7*#, 2*#)]` (program `A392399.P10272343163474577299`, by `A392399.P10272343163474577299.correct`). Lean does not check the parsing of the name. -/
def A392399 (n : ℕ) : ℤ :=
  (A392399.P10272343163474577299.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/9), C(2*n-7*#, 2*#)]` (program `A392399.P10272343163474577299`, by `A392399.P10272343163474577299.correct`). Lean does not check the parsing of the name. -/
def A392399.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392400.P16542195087535919003

`∑{#}[floor(n/2), C(2*n-#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392400.P16542195087535919003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (k : ℤ)).toNat (3 * k)

end

end A392400.P16542195087535919003

noncomputable section

/-- A392400: a(n) = Sum_{k=0..floor(n/2)} binomial(2*n-k,3*k).

Offset 0, canonical program `A392400.P16542195087535919003`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(2*n-#, 3*#)]` (program `A392400.P16542195087535919003`, by `A392400.P16542195087535919003.correct`). Lean does not check the parsing of the name. -/
def A392400 (n : ℕ) : ℤ :=
  (A392400.P16542195087535919003.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(2*n-#, 3*#)]` (program `A392400.P16542195087535919003`, by `A392400.P16542195087535919003.correct`). Lean does not check the parsing of the name. -/
def A392400.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392401.P2593509763252056948

`∑{#}[floor(2*n/5), C(2*n-2*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392401.P2593509763252056948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (2 * k : ℤ)).toNat (3 * k)

end

end A392401.P2593509763252056948

noncomputable section

/-- A392401: a(n) = Sum_{k=0..floor(2*n/5)} binomial(2*n-2*k,3*k).

Offset 0, canonical program `A392401.P2593509763252056948`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*n-2*#, 3*#)]` (program `A392401.P2593509763252056948`, by `A392401.P2593509763252056948.correct`). Lean does not check the parsing of the name. -/
def A392401 (n : ℕ) : ℤ :=
  (A392401.P2593509763252056948.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*n-2*#, 3*#)]` (program `A392401.P2593509763252056948`, by `A392401.P2593509763252056948.correct`). Lean does not check the parsing of the name. -/
def A392401.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392402.P4148536278628043714

`∑{#}[floor(n/3), C(2*n-3*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392402.P4148536278628043714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (3 * k : ℤ)).toNat (3 * k)

end

end A392402.P4148536278628043714

noncomputable section

/-- A392402: a(n) = Sum_{k=0..floor(n/3)} binomial(2*n-3*k,3*k).

Offset 0, canonical program `A392402.P4148536278628043714`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(2*n-3*#, 3*#)]` (program `A392402.P4148536278628043714`, by `A392402.P4148536278628043714.correct`). Lean does not check the parsing of the name. -/
def A392402 (n : ℕ) : ℤ :=
  (A392402.P4148536278628043714.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(2*n-3*#, 3*#)]` (program `A392402.P4148536278628043714`, by `A392402.P4148536278628043714.correct`). Lean does not check the parsing of the name. -/
def A392402.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392403.P12034169786468270815

`∑{#}[floor(2*n/7), C(2*n-4*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392403.P12034169786468270815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (4 * k : ℤ)).toNat (3 * k)

end

end A392403.P12034169786468270815

noncomputable section

/-- A392403: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*n-4*k,3*k).

Offset 0, canonical program `A392403.P12034169786468270815`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*n-4*#, 3*#)]` (program `A392403.P12034169786468270815`, by `A392403.P12034169786468270815.correct`). Lean does not check the parsing of the name. -/
def A392403 (n : ℕ) : ℤ :=
  (A392403.P12034169786468270815.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*n-4*#, 3*#)]` (program `A392403.P12034169786468270815`, by `A392403.P12034169786468270815.correct`). Lean does not check the parsing of the name. -/
def A392403.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392404.P4945171953850268135

`∑{#}[floor(n/4), C(2*n-5*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392404.P4945171953850268135
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (5 * k : ℤ)).toNat (3 * k)

end

end A392404.P4945171953850268135

noncomputable section

/-- A392404: a(n) = Sum_{k=0..floor(n/4)} binomial(2*n-5*k,3*k).

Offset 0, canonical program `A392404.P4945171953850268135`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*n-5*#, 3*#)]` (program `A392404.P4945171953850268135`, by `A392404.P4945171953850268135.correct`). Lean does not check the parsing of the name. -/
def A392404 (n : ℕ) : ℤ :=
  (A392404.P4945171953850268135.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*n-5*#, 3*#)]` (program `A392404.P4945171953850268135`, by `A392404.P4945171953850268135.correct`). Lean does not check the parsing of the name. -/
def A392404.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392405.P3487957200646375929

`∑{#}[floor(2*n/9), C(2*n-6*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392405.P3487957200646375929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 9⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (6 * k : ℤ)).toNat (3 * k)

end

end A392405.P3487957200646375929

noncomputable section

/-- A392405: a(n) = Sum_{k=0..floor(2*n/9)} binomial(2*n-6*k,3*k).

Offset 0, canonical program `A392405.P3487957200646375929`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/9), C(2*n-6*#, 3*#)]` (program `A392405.P3487957200646375929`, by `A392405.P3487957200646375929.correct`). Lean does not check the parsing of the name. -/
def A392405 (n : ℕ) : ℤ :=
  (A392405.P3487957200646375929.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/9), C(2*n-6*#, 3*#)]` (program `A392405.P3487957200646375929`, by `A392405.P3487957200646375929.correct`). Lean does not check the parsing of the name. -/
def A392405.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392415.P712935102460050653

`3*a(n-1)-3*a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=3, a(3)=9`
-/

namespace A392415.P712935102460050653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3, 9] fun n a =>
  3 * a (n - 1) - 3 * a (n - 3) + a (n - 4)

end

end A392415.P712935102460050653

noncomputable section

/-- A392415: Number of partitions of the vertices of the n-ladder graph into total dominating sets.

Offset 1, canonical program `A392415.P712935102460050653`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392415 (n : ℕ) : ℤ :=
  A392415.P712935102460050653.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392415.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392416.P5032385543742993191

`ogf((1-3x+2x^2-29x^3+91x^4-120x^5+46x^6+20x^7-44x^8+24x^9)/(1-6x+5x^2+13x^3-12x^4-45x^5+70x^6-26x^7-12x^8+20x^9-8x^10))`
-/

namespace A392416.P5032385543742993191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 2, -29, 91, -120, 46, 20, -44, 24] [1, -6, 5, 13, -12, -45, 70, -26, -12, 20, -8] n

end

end A392416.P5032385543742993191

noncomputable section

/-- A392416: Number of partitions of the vertices of the n X 3 grid graph into total dominating sets.

Offset 1, canonical program `A392416.P5032385543742993191`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392416 (n : ℕ) : ℤ :=
  A392416.P5032385543742993191.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392416.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392419.P17131793529135666337

`ogf((7-8x+50x^2-36x^3+60x^4-36x^5+4x^6+4x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A392419.P17131793529135666337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -8, 50, -36, 60, -36, 4, 4, -1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A392419.P17131793529135666337

noncomputable section

/-- A392419: Number of mutual-visibility sets in the n X 3 grid graph.

Offset 1, canonical program `A392419.P17131793529135666337`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392419 (n : ℕ) : ℤ :=
  A392419.P17131793529135666337.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392419.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392420.P11806029563261720009

`ogf((11-5x+228x^2+129x^3+683x^4+128x^5-350x^6-99x^7+290x^8-141x^9+22x^10)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A392420.P11806029563261720009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -5, 228, 129, 683, 128, -350, -99, 290, -141, 22] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A392420.P11806029563261720009

noncomputable section

/-- A392420: Number of mutual-visibility sets in the n X 4 grid graph.

Offset 1, canonical program `A392420.P11806029563261720009`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392420 (n : ℕ) : ℤ :=
  A392420.P11806029563261720009.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392420.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392421.P13628368402688059629

`C(n+1, 3)-(n+1)*C(floor(n/2), 2)`
-/

namespace A392421.P13628368402688059629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 3 : ℤ) - ((n + 1) * Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2 : ℤ)

end

end A392421.P13628368402688059629

noncomputable section

/-- A392421: Number of mutual-visibility sets of size 3 in the n-cycle graph.

Offset 1, canonical program `A392421.P13628368402688059629`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392421 (n : ℕ) : ℤ :=
  A392421.P13628368402688059629.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392421.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392428.P14076019216513898389

`∑{#}[floor(2*n/3), C(2*#, 2*n-3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392428.P14076019216513898389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) ((2 * n : ℤ) - (3 * k : ℤ)).toNat

end

end A392428.P14076019216513898389

noncomputable section

/-- A392428: a(n) = Sum_{k=0..floor(2*n/3)} binomial(2*k,2*n-3*k).

Offset 0, canonical program `A392428.P14076019216513898389`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(2*#, 2*n-3*#)]` (program `A392428.P14076019216513898389`, by `A392428.P14076019216513898389.correct`). Lean does not check the parsing of the name. -/
def A392428 (n : ℕ) : ℤ :=
  (A392428.P14076019216513898389.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(2*#, 2*n-3*#)]` (program `A392428.P14076019216513898389`, by `A392428.P14076019216513898389.correct`). Lean does not check the parsing of the name. -/
def A392428.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392429.P3672733301246797280

`∑{#}[floor(2*n/5), C(2*#, 2*n-5*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392429.P3672733301246797280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) ((2 * n : ℤ) - (5 * k : ℤ)).toNat

end

end A392429.P3672733301246797280

noncomputable section

/-- A392429: a(n) = Sum_{k=0..floor(2*n/5)} binomial(2*k,2*n-5*k).

Offset 0, canonical program `A392429.P3672733301246797280`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*#, 2*n-5*#)]` (program `A392429.P3672733301246797280`, by `A392429.P3672733301246797280.correct`). Lean does not check the parsing of the name. -/
def A392429 (n : ℕ) : ℤ :=
  (A392429.P3672733301246797280.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*#, 2*n-5*#)]` (program `A392429.P3672733301246797280`, by `A392429.P3672733301246797280.correct`). Lean does not check the parsing of the name. -/
def A392429.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392430.P14355003440480392453

`∑{#}[floor(2*n/7), C(2*#, 2*n-7*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392430.P14355003440480392453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) ((2 * n : ℤ) - (7 * k : ℤ)).toNat

end

end A392430.P14355003440480392453

noncomputable section

/-- A392430: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*k,2*n-7*k).

Offset 0, canonical program `A392430.P14355003440480392453`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*#, 2*n-7*#)]` (program `A392430.P14355003440480392453`, by `A392430.P14355003440480392453.correct`). Lean does not check the parsing of the name. -/
def A392430 (n : ℕ) : ℤ :=
  (A392430.P14355003440480392453.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*#, 2*n-7*#)]` (program `A392430.P14355003440480392453`, by `A392430.P14355003440480392453.correct`). Lean does not check the parsing of the name. -/
def A392430.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392431.P10017967093858917648

`∑{#}[2*n, C(3*#, 2*n-#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392431.P10017967093858917648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (3 * k) ((2 * n : ℤ) - (k : ℤ)).toNat

end

end A392431.P10017967093858917648

noncomputable section

/-- A392431: a(n) = Sum_{k=0..2*n} binomial(3*k,2*n-k).

Offset 0, canonical program `A392431.P10017967093858917648`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[2*n, C(3*#, 2*n-#)]` (program `A392431.P10017967093858917648`, by `A392431.P10017967093858917648.correct`). Lean does not check the parsing of the name. -/
def A392431 (n : ℕ) : ℤ :=
  (A392431.P10017967093858917648.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[2*n, C(3*#, 2*n-#)]` (program `A392431.P10017967093858917648`, by `A392431.P10017967093858917648.correct`). Lean does not check the parsing of the name. -/
def A392431.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392432.P9461797818620958663

`∑{#}[floor(2*n/3), C(3*#, 2*n-3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392432.P9461797818620958663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * k) ((2 * n : ℤ) - (3 * k : ℤ)).toNat

end

end A392432.P9461797818620958663

noncomputable section

/-- A392432: a(n) = Sum_{k=0..floor(2*n/3)} binomial(3*k,2*n-3*k).

Offset 0, canonical program `A392432.P9461797818620958663`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(3*#, 2*n-3*#)]` (program `A392432.P9461797818620958663`, by `A392432.P9461797818620958663.correct`). Lean does not check the parsing of the name. -/
def A392432 (n : ℕ) : ℤ :=
  (A392432.P9461797818620958663.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(3*#, 2*n-3*#)]` (program `A392432.P9461797818620958663`, by `A392432.P9461797818620958663.correct`). Lean does not check the parsing of the name. -/
def A392432.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392433.P1134898181162821299

`∑{#}[floor(n/2), C(3*#, 2*n-4*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392433.P1134898181162821299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * k) ((2 * n : ℤ) - (4 * k : ℤ)).toNat

end

end A392433.P1134898181162821299

noncomputable section

/-- A392433: a(n) = Sum_{k=0..floor(n/2)} binomial(3*k,2*n-4*k).

Offset 0, canonical program `A392433.P1134898181162821299`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(3*#, 2*n-4*#)]` (program `A392433.P1134898181162821299`, by `A392433.P1134898181162821299.correct`). Lean does not check the parsing of the name. -/
def A392433 (n : ℕ) : ℤ :=
  (A392433.P1134898181162821299.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(3*#, 2*n-4*#)]` (program `A392433.P1134898181162821299`, by `A392433.P1134898181162821299.correct`). Lean does not check the parsing of the name. -/
def A392433.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392434.P18344688683824227365

`∑{#}[floor(2*n/5), C(3*#, 2*n-5*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392434.P18344688683824227365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * k) ((2 * n : ℤ) - (5 * k : ℤ)).toNat

end

end A392434.P18344688683824227365

noncomputable section

/-- A392434: a(n) = Sum_{k=0..floor(2*n/5)} binomial(3*k,2*n-5*k).

Offset 0, canonical program `A392434.P18344688683824227365`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(3*#, 2*n-5*#)]` (program `A392434.P18344688683824227365`, by `A392434.P18344688683824227365.correct`). Lean does not check the parsing of the name. -/
def A392434 (n : ℕ) : ℤ :=
  (A392434.P18344688683824227365.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(3*#, 2*n-5*#)]` (program `A392434.P18344688683824227365`, by `A392434.P18344688683824227365.correct`). Lean does not check the parsing of the name. -/
def A392434.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392435.P4079056067251488163

`∑{#}[floor(n/3), C(3*#, 2*n-6*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392435.P4079056067251488163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * k) ((2 * n : ℤ) - (6 * k : ℤ)).toNat

end

end A392435.P4079056067251488163

noncomputable section

/-- A392435: a(n) = Sum_{k=0..floor(n/3)} binomial(3*k,2*n-6*k).

Offset 0, canonical program `A392435.P4079056067251488163`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(3*#, 2*n-6*#)]` (program `A392435.P4079056067251488163`, by `A392435.P4079056067251488163.correct`). Lean does not check the parsing of the name. -/
def A392435 (n : ℕ) : ℤ :=
  (A392435.P4079056067251488163.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(3*#, 2*n-6*#)]` (program `A392435.P4079056067251488163`, by `A392435.P4079056067251488163.correct`). Lean does not check the parsing of the name. -/
def A392435.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392436.P3660058722768972547

`∑{#}[floor(2*n/7), C(3*#, 2*n-7*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392436.P3660058722768972547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * k) ((2 * n : ℤ) - (7 * k : ℤ)).toNat

end

end A392436.P3660058722768972547

noncomputable section

/-- A392436: a(n) = Sum_{k=0..floor(2*n/7)} binomial(3*k,2*n-7*k).

Offset 0, canonical program `A392436.P3660058722768972547`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(3*#, 2*n-7*#)]` (program `A392436.P3660058722768972547`, by `A392436.P3660058722768972547.correct`). Lean does not check the parsing of the name. -/
def A392436 (n : ℕ) : ℤ :=
  (A392436.P3660058722768972547.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(3*#, 2*n-7*#)]` (program `A392436.P3660058722768972547`, by `A392436.P3660058722768972547.correct`). Lean does not check the parsing of the name. -/
def A392436.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392441.P6831337844868276793

`ogf((36x+145x^2+58x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A392441.P6831337844868276793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 36, 145, 58, 1] [1, -6, 15, -20, 15, -6, 1] n

end

end A392441.P6831337844868276793

noncomputable section

/-- A392441: a(n) is the sum of n consecutive triangular numbers immediately preceding a triangular number T(k), which is also equal to the sum of n-1 consecutive triangular numbers immediately following T(k).

Offset 1, canonical program `A392441.P6831337844868276793`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392441 (n : ℕ) : ℤ :=
  A392441.P6831337844868276793.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392441.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392447.P17136003501786067849

`∏{e}[1+n, val(#, 2)+1]`
-/

namespace A392447.P17136003501786067849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (SequenceMachineLib.valuation (Nat.factorization (f1 n) p) 2 + 1)

end

end A392447.P17136003501786067849

noncomputable section

/-- A392447: The number of exponential divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

Offset 1, canonical program `A392447.P17136003501786067849`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392447 (n : ℕ) : ℤ :=
  (A392447.P17136003501786067849.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392447.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392452.P10509127174743125491

`∏{e}[n+1, #-val(#!, 2)]`
-/

namespace A392452.P10509127174743125491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2 : ℤ))

end

end A392452.P10509127174743125491

noncomputable section

/-- A392452: The number of coreful infinitary divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

Offset 1, canonical program `A392452.P10509127174743125491`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392452 (n : ℕ) : ℤ :=
  A392452.P10509127174743125491.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392452.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392454.P12091994583889596618

`∑{#}[floor(2*n/3), C(2*#+1, 2*n-3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392454.P12091994583889596618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (3 * k : ℤ)).toNat

end

end A392454.P12091994583889596618

noncomputable section

/-- A392454: a(n) = Sum_{k=0..floor(2*n/3)} binomial(2*k+1,2*n-3*k).

Offset 0, canonical program `A392454.P12091994583889596618`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(2*#+1, 2*n-3*#)]` (program `A392454.P12091994583889596618`, by `A392454.P12091994583889596618.correct`). Lean does not check the parsing of the name. -/
def A392454 (n : ℕ) : ℤ :=
  (A392454.P12091994583889596618.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(2*#+1, 2*n-3*#)]` (program `A392454.P12091994583889596618`, by `A392454.P12091994583889596618.correct`). Lean does not check the parsing of the name. -/
def A392454.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392455.P11839935185542378380

`∑{#}[floor(2*n/5), C(2*#+1, 2*n-5*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392455.P11839935185542378380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (5 * k : ℤ)).toNat

end

end A392455.P11839935185542378380

noncomputable section

/-- A392455: a(n) = Sum_{k=0..floor(2*n/5)} binomial(2*k+1,2*n-5*k).

Offset 0, canonical program `A392455.P11839935185542378380`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*#+1, 2*n-5*#)]` (program `A392455.P11839935185542378380`, by `A392455.P11839935185542378380.correct`). Lean does not check the parsing of the name. -/
def A392455 (n : ℕ) : ℤ :=
  (A392455.P11839935185542378380.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*#+1, 2*n-5*#)]` (program `A392455.P11839935185542378380`, by `A392455.P11839935185542378380.correct`). Lean does not check the parsing of the name. -/
def A392455.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392456.P4892170984643066651

`∑{#}[floor(2*n/7), C(2*#+1, 2*n-7*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392456.P4892170984643066651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (7 * k : ℤ)).toNat

end

end A392456.P4892170984643066651

noncomputable section

/-- A392456: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*k+1,2*n-7*k).

Offset 0, canonical program `A392456.P4892170984643066651`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*#+1, 2*n-7*#)]` (program `A392456.P4892170984643066651`, by `A392456.P4892170984643066651.correct`). Lean does not check the parsing of the name. -/
def A392456 (n : ℕ) : ℤ :=
  (A392456.P4892170984643066651.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*#+1, 2*n-7*#)]` (program `A392456.P4892170984643066651`, by `A392456.P4892170984643066651.correct`). Lean does not check the parsing of the name. -/
def A392456.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392473.P4934109314884397624

`a(n-1)+a(floor(sqrt(n-1))²)` with `a(0)=0, a(1)=1`
-/

namespace A392473.P4934109314884397624
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (Int.sqrt ((n : ℤ) - 1) ^ 2).toNat

end

end A392473.P4934109314884397624

noncomputable section

/-- A392473: a(0) = 0, a(1) = 1; otherwise, a(n) = a(n-1) + a(m), where m is the greatest square < n.

Offset 0, canonical program `A392473.P4934109314884397624`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392473 (n : ℕ) : ℤ :=
  (A392473.P4934109314884397624.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392473.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392478.P6871897596749963138

`15*a(n-1)-13*a(n-2)+3*a(n-3)` with `a(0)=3, a(1)=15, a(2)=199`
-/

namespace A392478.P6871897596749963138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 15, 199] fun n a =>
  15 * a (n - 1) - 13 * a (n - 2) + 3 * a (n - 3)

end

end A392478.P6871897596749963138

noncomputable section

/-- A392478: Number of dominating sets in the n-necklace graph.

Offset 0, canonical program `A392478.P6871897596749963138`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392478 (n : ℕ) : ℤ :=
  A392478.P6871897596749963138.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392478.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392487.P8485794666572510329

`∑{#}[floor((2*n+1)/5), C(2*#+1, 2*n-5*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392487.P8485794666572510329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n + 1 : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (5 * k : ℤ) + 1).toNat

end

end A392487.P8485794666572510329

noncomputable section

/-- A392487: a(n) = Sum_{k=0..floor((2*n+1)/5)} binomial(2*k+1,2*n-5*k+1).

Offset 0, canonical program `A392487.P8485794666572510329`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor((2*n+1)/5), C(2*#+1, 2*n-5*#+1)]` (program `A392487.P8485794666572510329`, by `A392487.P8485794666572510329.correct`). Lean does not check the parsing of the name. -/
def A392487 (n : ℕ) : ℤ :=
  (A392487.P8485794666572510329.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor((2*n+1)/5), C(2*#+1, 2*n-5*#+1)]` (program `A392487.P8485794666572510329`, by `A392487.P8485794666572510329.correct`). Lean does not check the parsing of the name. -/
def A392487.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392488.P9623212066053453678

`∑{#}[floor((2*n+1)/7), C(2*#+1, 2*n-7*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392488.P9623212066053453678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n + 1 : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k + 1) ((2 * n : ℤ) - (7 * k : ℤ) + 1).toNat

end

end A392488.P9623212066053453678

noncomputable section

/-- A392488: a(n) = Sum_{k=0..floor((2*n+1)/7)} binomial(2*k+1,2*n-7*k+1).

Offset 0, canonical program `A392488.P9623212066053453678`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor((2*n+1)/7), C(2*#+1, 2*n-7*#+1)]` (program `A392488.P9623212066053453678`, by `A392488.P9623212066053453678.correct`). Lean does not check the parsing of the name. -/
def A392488 (n : ℕ) : ℤ :=
  (A392488.P9623212066053453678.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor((2*n+1)/7), C(2*#+1, 2*n-7*#+1)]` (program `A392488.P9623212066053453678`, by `A392488.P9623212066053453678.correct`). Lean does not check the parsing of the name. -/
def A392488.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392489.P7666808766248068551

`∑{#}[floor(n/2), C(#+1, 2*n-4*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392489.P7666808766248068551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (k + 1) ((2 * n : ℤ) - (4 * k : ℤ) + 1).toNat

end

end A392489.P7666808766248068551

noncomputable section

/-- A392489: a(n) = Sum_{k=0..floor(n/2)} binomial(k+1,2*n-4*k+1).

Offset 0, canonical program `A392489.P7666808766248068551`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+1, 2*n-4*#+1)]` (program `A392489.P7666808766248068551`, by `A392489.P7666808766248068551.correct`). Lean does not check the parsing of the name. -/
def A392489 (n : ℕ) : ℤ :=
  (A392489.P7666808766248068551.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+1, 2*n-4*#+1)]` (program `A392489.P7666808766248068551`, by `A392489.P7666808766248068551.correct`). Lean does not check the parsing of the name. -/
def A392489.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392490.P16833119416044783233

`∑{#}[floor(n/3), C(#+1, 2*n-6*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392490.P16833119416044783233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (k + 1) ((2 * n : ℤ) - (6 * k : ℤ) + 1).toNat

end

end A392490.P16833119416044783233

noncomputable section

/-- A392490: a(n) = Sum_{k=0..floor(n/3)} binomial(k+1,2*n-6*k+1).

Offset 0, canonical program `A392490.P16833119416044783233`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(#+1, 2*n-6*#+1)]` (program `A392490.P16833119416044783233`, by `A392490.P16833119416044783233.correct`). Lean does not check the parsing of the name. -/
def A392490 (n : ℕ) : ℤ :=
  (A392490.P16833119416044783233.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(#+1, 2*n-6*#+1)]` (program `A392490.P16833119416044783233`, by `A392490.P16833119416044783233.correct`). Lean does not check the parsing of the name. -/
def A392490.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392491.P9841918489896947572

`∑{#}[floor(n/4), C(#+1, 2*n-8*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392491.P9841918489896947572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (k + 1) ((2 * n : ℤ) - (8 * k : ℤ) + 1).toNat

end

end A392491.P9841918489896947572

noncomputable section

/-- A392491: a(n) = Sum_{k=0..floor(n/4)} binomial(k+1,2*n-8*k+1).

Offset 0, canonical program `A392491.P9841918489896947572`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(#+1, 2*n-8*#+1)]` (program `A392491.P9841918489896947572`, by `A392491.P9841918489896947572.correct`). Lean does not check the parsing of the name. -/
def A392491 (n : ℕ) : ℤ :=
  (A392491.P9841918489896947572.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(#+1, 2*n-8*#+1)]` (program `A392491.P9841918489896947572`, by `A392491.P9841918489896947572.correct`). Lean does not check the parsing of the name. -/
def A392491.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392517.P10327542545550225873

`∑[fp[C(n, 2)+1]]`
-/

namespace A392517.P10327542545550225873
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392517.P10327542545550225873

noncomputable section

/-- A392517: a(n) is the minimum diameter of a n-element set of integers for which no nonzero d has more than d-1 representations as a difference of elements of the set.

Offset 1, canonical program `A392517.P10327542545550225873`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392517 (n : ℕ) : ℤ :=
  (A392517.P10327542545550225873.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392517.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392531.P17363857172919246622

`ogf((18x+150x^2+264x^3+134x^4+10x^5)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`
-/

namespace A392531.P17363857172919246622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 18, 150, 264, 134, 10] [1, -2, -1, 4, -1, -2, 1] n

end

end A392531.P17363857172919246622

noncomputable section

/-- A392531: Detour index of the n-necklace graph.

Offset 0, canonical program `A392531.P17363857172919246622`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392531 (n : ℕ) : ℤ :=
  A392531.P17363857172919246622.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392531.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392540.P278826574860282482

`ogf(1/(1-2x+x^2-x^5))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392540.P278826574860282482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 1, 0, 0, -1] n

end

end A392540.P278826574860282482

noncomputable section

/-- A392540: Expansion of 1 / ((1-x)^2 - x^5).

Offset 0, canonical program `A392540.P278826574860282482`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^5))` (program `A392540.P278826574860282482`, by `A392540.P278826574860282482.correct`). Lean does not check the parsing of the name. -/
def A392540 (n : ℕ) : ℤ :=
  A392540.P278826574860282482.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^5))` (program `A392540.P278826574860282482`, by `A392540.P278826574860282482.correct`). Lean does not check the parsing of the name. -/
def A392540.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392541.P3744005679357272477

`ogf(1/(1-2x+x^2-x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392541.P3744005679357272477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 1, 0, 0, 0, -1] n

end

end A392541.P3744005679357272477

noncomputable section

/-- A392541: Expansion of 1 / ((1-x)^2 - x^6).

Offset 0, canonical program `A392541.P3744005679357272477`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^6))` (program `A392541.P3744005679357272477`, by `A392541.P3744005679357272477.correct`). Lean does not check the parsing of the name. -/
def A392541 (n : ℕ) : ℤ :=
  A392541.P3744005679357272477.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^6))` (program `A392541.P3744005679357272477`, by `A392541.P3744005679357272477.correct`). Lean does not check the parsing of the name. -/
def A392541.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392542.P6245958975022901070

`ogf(1/(1-4x+6x^2-4x^3+x^4-x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392542.P6245958975022901070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 6, -4, 1, 0, -1] n

end

end A392542.P6245958975022901070

noncomputable section

/-- A392542: Expansion of 1 / ((1-x)^4 - x^6).

Offset 0, canonical program `A392542.P6245958975022901070`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-x^6))` (program `A392542.P6245958975022901070`, by `A392542.P6245958975022901070.correct`). Lean does not check the parsing of the name. -/
def A392542 (n : ℕ) : ℤ :=
  A392542.P6245958975022901070.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-x^6))` (program `A392542.P6245958975022901070`, by `A392542.P6245958975022901070.correct`). Lean does not check the parsing of the name. -/
def A392542.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392543.P4168456153235537033

`ogf(1/(1-2x+x^2-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392543.P4168456153235537033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 1, 0, 0, 0, 0, -1] n

end

end A392543.P4168456153235537033

noncomputable section

/-- A392543: Expansion of 1 / ((1-x)^2 - x^7).

Offset 0, canonical program `A392543.P4168456153235537033`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^7))` (program `A392543.P4168456153235537033`, by `A392543.P4168456153235537033.correct`). Lean does not check the parsing of the name. -/
def A392543 (n : ℕ) : ℤ :=
  A392543.P4168456153235537033.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^7))` (program `A392543.P4168456153235537033`, by `A392543.P4168456153235537033.correct`). Lean does not check the parsing of the name. -/
def A392543.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392544.P3085749570705167695

`ogf(1/(1-3x+3x^2-x^3-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392544.P3085749570705167695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, 3, -1, 0, 0, 0, -1] n

end

end A392544.P3085749570705167695

noncomputable section

/-- A392544: Expansion of 1 / ((1-x)^3 - x^7).

Offset 0, canonical program `A392544.P3085749570705167695`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x+3x^2-x^3-x^7))` (program `A392544.P3085749570705167695`, by `A392544.P3085749570705167695.correct`). Lean does not check the parsing of the name. -/
def A392544 (n : ℕ) : ℤ :=
  A392544.P3085749570705167695.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-3x+3x^2-x^3-x^7))` (program `A392544.P3085749570705167695`, by `A392544.P3085749570705167695.correct`). Lean does not check the parsing of the name. -/
def A392544.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392545.P16982425835040831362

`ogf(1/(1-4x+6x^2-4x^3+x^4-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392545.P16982425835040831362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 6, -4, 1, 0, 0, -1] n

end

end A392545.P16982425835040831362

noncomputable section

/-- A392545: Expansion of 1 / ((1-x)^4 - x^7).

Offset 0, canonical program `A392545.P16982425835040831362`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-x^7))` (program `A392545.P16982425835040831362`, by `A392545.P16982425835040831362.correct`). Lean does not check the parsing of the name. -/
def A392545 (n : ℕ) : ℤ :=
  A392545.P16982425835040831362.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-x^7))` (program `A392545.P16982425835040831362`, by `A392545.P16982425835040831362.correct`). Lean does not check the parsing of the name. -/
def A392545.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392546.P14662061870023942434

`ogf(1/(1-5x+10x^2-10x^3+5x^4-x^5-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392546.P14662061870023942434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 10, -10, 5, -1, 0, -1] n

end

end A392546.P14662061870023942434

noncomputable section

/-- A392546: Expansion of 1 / ((1-x)^5 - x^7).

Offset 0, canonical program `A392546.P14662061870023942434`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-5x+10x^2-10x^3+5x^4-x^5-x^7))` (program `A392546.P14662061870023942434`, by `A392546.P14662061870023942434.correct`). Lean does not check the parsing of the name. -/
def A392546 (n : ℕ) : ℤ :=
  A392546.P14662061870023942434.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-5x+10x^2-10x^3+5x^4-x^5-x^7))` (program `A392546.P14662061870023942434`, by `A392546.P14662061870023942434.correct`). Lean does not check the parsing of the name. -/
def A392546.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392547.P5007982579981245019

`ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392547.P5007982579981245019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 15, -20, 15, -6, 1, -1] n

end

end A392547.P5007982579981245019

noncomputable section

/-- A392547: Expansion of 1 / ((1-x)^6 - x^7).

Offset 0, canonical program `A392547.P5007982579981245019`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6-x^7))` (program `A392547.P5007982579981245019`, by `A392547.P5007982579981245019.correct`). Lean does not check the parsing of the name. -/
def A392547 (n : ℕ) : ℤ :=
  A392547.P5007982579981245019.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6-x^7))` (program `A392547.P5007982579981245019`, by `A392547.P5007982579981245019.correct`). Lean does not check the parsing of the name. -/
def A392547.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392552.P10664071544742040902

`ogf(1/(1-4x+6x^2-4x^3-x^4+4x^5-2x^6+x^8))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392552.P10664071544742040902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 6, -4, -1, 4, -2, 0, 1] n

end

end A392552.P10664071544742040902

noncomputable section

/-- A392552: Expansion of 1 / ((1-x)^2 - x^4)^2.

Offset 0, canonical program `A392552.P10664071544742040902`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3-x^4+4x^5-2x^6+x^8))` (program `A392552.P10664071544742040902`, by `A392552.P10664071544742040902.correct`). Lean does not check the parsing of the name. -/
def A392552 (n : ℕ) : ℤ :=
  A392552.P10664071544742040902.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3-x^4+4x^5-2x^6+x^8))` (program `A392552.P10664071544742040902`, by `A392552.P10664071544742040902.correct`). Lean does not check the parsing of the name. -/
def A392552.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392553.P4453686680860327887

`ogf(1/(1-4x+6x^2-4x^3+x^4-2x^5+4x^6-2x^7+x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392553.P4453686680860327887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 6, -4, 1, -2, 4, -2, 0, 0, 1] n

end

end A392553.P4453686680860327887

noncomputable section

/-- A392553: Expansion of 1 / ((1-x)^2 - x^5)^2.

Offset 0, canonical program `A392553.P4453686680860327887`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^5+4x^6-2x^7+x^10))` (program `A392553.P4453686680860327887`, by `A392553.P4453686680860327887.correct`). Lean does not check the parsing of the name. -/
def A392553 (n : ℕ) : ℤ :=
  A392553.P4453686680860327887.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^5+4x^6-2x^7+x^10))` (program `A392553.P4453686680860327887`, by `A392553.P4453686680860327887.correct`). Lean does not check the parsing of the name. -/
def A392553.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392554.P17253667815891835020

`ogf(1/(1-4x+6x^2-4x^3+x^4-2x^6+4x^7-2x^8+x^12))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392554.P17253667815891835020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -4, 6, -4, 1, 0, -2, 4, -2, 0, 0, 0, 1] n

end

end A392554.P17253667815891835020

noncomputable section

/-- A392554: Expansion of 1 / ((1-x)^2 - x^6)^2.

Offset 0, canonical program `A392554.P17253667815891835020`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^6+4x^7-2x^8+x^12))` (program `A392554.P17253667815891835020`, by `A392554.P17253667815891835020.correct`). Lean does not check the parsing of the name. -/
def A392554 (n : ℕ) : ℤ :=
  A392554.P17253667815891835020.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-4x+6x^2-4x^3+x^4-2x^6+4x^7-2x^8+x^12))` (program `A392554.P17253667815891835020`, by `A392554.P17253667815891835020.correct`). Lean does not check the parsing of the name. -/
def A392554.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392578.P10088105604886602802

`ogf(1/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392578.P10088105604886602802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 22, -26, 17, -6, 1] n

end

end A392578.P10088105604886602802

noncomputable section

/-- A392578: Expansion of 1 / ((1-x)^3 - x)^2.

Offset 0, canonical program `A392578.P10088105604886602802`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))` (program `A392578.P10088105604886602802`, by `A392578.P10088105604886602802.correct`). Lean does not check the parsing of the name. -/
def A392578 (n : ℕ) : ℤ :=
  A392578.P10088105604886602802.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+22x^2-26x^3+17x^4-6x^5+x^6))` (program `A392578.P10088105604886602802`, by `A392578.P10088105604886602802.correct`). Lean does not check the parsing of the name. -/
def A392578.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392579.P9642938909060208145

`ogf(1/(1-10x+37x^2-68x^3+78x^4-58x^5+28x^6-8x^7+x^8))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392579.P9642938909060208145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 37, -68, 78, -58, 28, -8, 1] n

end

end A392579.P9642938909060208145

noncomputable section

/-- A392579: Expansion of 1 / ((1-x)^4 - x)^2.

Offset 0, canonical program `A392579.P9642938909060208145`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+37x^2-68x^3+78x^4-58x^5+28x^6-8x^7+x^8))` (program `A392579.P9642938909060208145`, by `A392579.P9642938909060208145.correct`). Lean does not check the parsing of the name. -/
def A392579 (n : ℕ) : ℤ :=
  A392579.P9642938909060208145.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+37x^2-68x^3+78x^4-58x^5+28x^6-8x^7+x^8))` (program `A392579.P9642938909060208145`, by `A392579.P9642938909060208145.correct`). Lean does not check the parsing of the name. -/
def A392579.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392580.P5845465751003165394

`ogf(1/(1-12x+56x^2-140x^3+230x^4-262x^5+212x^6-120x^7+45x^8-10x^9+x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392580.P5845465751003165394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -12, 56, -140, 230, -262, 212, -120, 45, -10, 1] n

end

end A392580.P5845465751003165394

noncomputable section

/-- A392580: Expansion of 1 / ((1-x)^5 - x)^2.

Offset 0, canonical program `A392580.P5845465751003165394`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+56x^2-140x^3+230x^4-262x^5+212x^6-120x^7+45x^8-10x^9+x^10))` (program `A392580.P5845465751003165394`, by `A392580.P5845465751003165394.correct`). Lean does not check the parsing of the name. -/
def A392580 (n : ℕ) : ℤ :=
  A392580.P5845465751003165394.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+56x^2-140x^3+230x^4-262x^5+212x^6-120x^7+45x^8-10x^9+x^10))` (program `A392580.P5845465751003165394`, by `A392580.P5845465751003165394.correct`). Lean does not check the parsing of the name. -/
def A392580.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392581.P7704139350939474602

`ogf(1/(1-6x+13x^2-14x^3+10x^4-4x^5+x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392581.P7704139350939474602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 13, -14, 10, -4, 1] n

end

end A392581.P7704139350939474602

noncomputable section

/-- A392581: Expansion of 1 / ((1-x)^3 - x^2)^2.

Offset 0, canonical program `A392581.P7704139350939474602`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+13x^2-14x^3+10x^4-4x^5+x^6))` (program `A392581.P7704139350939474602`, by `A392581.P7704139350939474602.correct`). Lean does not check the parsing of the name. -/
def A392581 (n : ℕ) : ℤ :=
  A392581.P7704139350939474602.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+13x^2-14x^3+10x^4-4x^5+x^6))` (program `A392581.P7704139350939474602`, by `A392581.P7704139350939474602.correct`). Lean does not check the parsing of the name. -/
def A392581.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392582.P8391907930882077202

`ogf(1/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392582.P8391907930882077202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 26, -48, 59, -48, 26, -8, 1] n

end

end A392582.P8391907930882077202

noncomputable section

/-- A392582: Expansion of 1 / ((1-x)^4 - x^2)^2.

Offset 0, canonical program `A392582.P8391907930882077202`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))` (program `A392582.P8391907930882077202`, by `A392582.P8391907930882077202.correct`). Lean does not check the parsing of the name. -/
def A392582 (n : ℕ) : ℤ :=
  A392582.P8391907930882077202.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+26x^2-48x^3+59x^4-48x^5+26x^6-8x^7+x^8))` (program `A392582.P8391907930882077202`, by `A392582.P8391907930882077202.correct`). Lean does not check the parsing of the name. -/
def A392582.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392583.P834270837682681426

`ogf(1/(1-10x+43x^2-110x^3+191x^4-232x^5+200x^6-118x^7+45x^8-10x^9+x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392583.P834270837682681426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 43, -110, 191, -232, 200, -118, 45, -10, 1] n

end

end A392583.P834270837682681426

noncomputable section

/-- A392583: Expansion of 1 / ((1-x)^5 - x^2)^2.

Offset 0, canonical program `A392583.P834270837682681426`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+43x^2-110x^3+191x^4-232x^5+200x^6-118x^7+45x^8-10x^9+x^10))` (program `A392583.P834270837682681426`, by `A392583.P834270837682681426.correct`). Lean does not check the parsing of the name. -/
def A392583 (n : ℕ) : ℤ :=
  A392583.P834270837682681426.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+43x^2-110x^3+191x^4-232x^5+200x^6-118x^7+45x^8-10x^9+x^10))` (program `A392583.P834270837682681426`, by `A392583.P834270837682681426.correct`). Lean does not check the parsing of the name. -/
def A392583.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392584.P100911584461057635

`ogf(1/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392584.P100911584461057635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 15, -22, 21, -12, 4] n

end

end A392584.P100911584461057635

noncomputable section

/-- A392584: Expansion of 1 / ((1-x)^3 - x^3)^2.

Offset 0, canonical program `A392584.P100911584461057635`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))` (program `A392584.P100911584461057635`, by `A392584.P100911584461057635.correct`). Lean does not check the parsing of the name. -/
def A392584 (n : ℕ) : ℤ :=
  A392584.P100911584461057635.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-22x^3+21x^4-12x^5+4x^6))` (program `A392584.P100911584461057635`, by `A392584.P100911584461057635.correct`). Lean does not check the parsing of the name. -/
def A392584.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392585.P12874651179010104792

`ogf(1/(1-8x+28x^2-58x^3+78x^4-68x^5+37x^6-10x^7+x^8))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392585.P12874651179010104792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 28, -58, 78, -68, 37, -10, 1] n

end

end A392585.P12874651179010104792

noncomputable section

/-- A392585: Expansion of 1 / ((1-x)^4 - x^3)^2.

Offset 0, canonical program `A392585.P12874651179010104792`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-58x^3+78x^4-68x^5+37x^6-10x^7+x^8))` (program `A392585.P12874651179010104792`, by `A392585.P12874651179010104792.correct`). Lean does not check the parsing of the name. -/
def A392585 (n : ℕ) : ℤ :=
  A392585.P12874651179010104792.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-58x^3+78x^4-68x^5+37x^6-10x^7+x^8))` (program `A392585.P12874651179010104792`, by `A392585.P12874651179010104792.correct`). Lean does not check the parsing of the name. -/
def A392585.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392586.P7883438206626576855

`ogf(1/(1-10x+45x^2-122x^3+220x^4-272x^5+231x^6-130x^7+47x^8-10x^9+x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392586.P7883438206626576855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 45, -122, 220, -272, 231, -130, 47, -10, 1] n

end

end A392586.P7883438206626576855

noncomputable section

/-- A392586: Expansion of 1 / ((1-x)^5 - x^3)^2.

Offset 0, canonical program `A392586.P7883438206626576855`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-122x^3+220x^4-272x^5+231x^6-130x^7+47x^8-10x^9+x^10))` (program `A392586.P7883438206626576855`, by `A392586.P7883438206626576855.correct`). Lean does not check the parsing of the name. -/
def A392586 (n : ℕ) : ℤ :=
  A392586.P7883438206626576855.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-122x^3+220x^4-272x^5+231x^6-130x^7+47x^8-10x^9+x^10))` (program `A392586.P7883438206626576855`, by `A392586.P7883438206626576855.correct`). Lean does not check the parsing of the name. -/
def A392586.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392587.P7012137870044200979

`ogf(1/(1-6x+15x^2-20x^3+13x^4-5x^6+2x^7+x^8))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392587.P7012137870044200979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 15, -20, 13, 0, -5, 2, 1] n

end

end A392587.P7012137870044200979

noncomputable section

/-- A392587: Expansion of 1 / ((1-x)^3 - x^4)^2.

Offset 0, canonical program `A392587.P7012137870044200979`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+13x^4-5x^6+2x^7+x^8))` (program `A392587.P7012137870044200979`, by `A392587.P7012137870044200979.correct`). Lean does not check the parsing of the name. -/
def A392587 (n : ℕ) : ℤ :=
  A392587.P7012137870044200979.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+15x^2-20x^3+13x^4-5x^6+2x^7+x^8))` (program `A392587.P7012137870044200979`, by `A392587.P7012137870044200979.correct`). Lean does not check the parsing of the name. -/
def A392587.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392588.P73157773485409300

`ogf(1/(1-8x+28x^2-56x^3+68x^4-48x^5+16x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392588.P73157773485409300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 28, -56, 68, -48, 16] n

end

end A392588.P73157773485409300

noncomputable section

/-- A392588: Expansion of 1 / ((1-x)^4 - x^4)^2.

Offset 0, canonical program `A392588.P73157773485409300`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-56x^3+68x^4-48x^5+16x^6))` (program `A392588.P73157773485409300`, by `A392588.P73157773485409300.correct`). Lean does not check the parsing of the name. -/
def A392588 (n : ℕ) : ℤ :=
  A392588.P73157773485409300.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-56x^3+68x^4-48x^5+16x^6))` (program `A392588.P73157773485409300`, by `A392588.P73157773485409300.correct`). Lean does not check the parsing of the name. -/
def A392588.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392589.P6337177248237213265

`ogf(1/(1-10x+45x^2-120x^3+208x^4-242x^5+190x^6-100x^7+36x^8-8x^9+x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392589.P6337177248237213265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 45, -120, 208, -242, 190, -100, 36, -8, 1] n

end

end A392589.P6337177248237213265

noncomputable section

/-- A392589: Expansion of 1 / ((1-x)^5 - x^4)^2.

Offset 0, canonical program `A392589.P6337177248237213265`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-120x^3+208x^4-242x^5+190x^6-100x^7+36x^8-8x^9+x^10))` (program `A392589.P6337177248237213265`, by `A392589.P6337177248237213265.correct`). Lean does not check the parsing of the name. -/
def A392589 (n : ℕ) : ℤ :=
  A392589.P6337177248237213265.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-120x^3+208x^4-242x^5+190x^6-100x^7+36x^8-8x^9+x^10))` (program `A392589.P6337177248237213265`, by `A392589.P6337177248237213265.correct`). Lean does not check the parsing of the name. -/
def A392589.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392590.P11969927368070026159

`a(n-1)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4, a(4)=5`
-/

namespace A392590.P11969927368070026159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 4, 5] fun n a =>
  a (n - 1) + a (n - 4) - a (n - 5)

end

end A392590.P11969927368070026159

noncomputable section

/-- A392590: Upper irredundance and domination number of the n-Moebius ladder.

Offset 1, canonical program `A392590.P11969927368070026159`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392590 (n : ℕ) : ℤ :=
  A392590.P11969927368070026159.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392590.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392620.P12808742823013400187

`4*a(n-1)-3*a(n-2)+2*a(n-3)` with `a(0)=4, a(1)=10, a(2)=34`
-/

namespace A392620.P12808742823013400187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 10, 34] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2) + 2 * a (n - 3)

end

end A392620.P12808742823013400187

noncomputable section

/-- A392620: Number of maximal independent vertex sets in the n-necklace graph.

Offset 1, canonical program `A392620.P12808742823013400187`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392620 (n : ℕ) : ℤ :=
  A392620.P12808742823013400187.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392620.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392628.P6323033129836470467

`∏{e}[n+1, val(#+1, 2)+1]`
-/

namespace A392628.P6323033129836470467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (SequenceMachineLib.valuation (Nat.factorization (f1 n) p + 1) 2 + 1)

end

end A392628.P6323033129836470467

noncomputable section

/-- A392628: The number of infinitary divisors of n that are numbers whose number of divisors is a power of 2.

Offset 1, canonical program `A392628.P6323033129836470467`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392628 (n : ℕ) : ℤ :=
  (A392628.P6323033129836470467.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392628.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392629.P12160566177699602507

`∏{e}[1+n, val(#+1, 2)]`
-/

namespace A392629.P12160566177699602507
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorization (f1 n) p + 1) 2

end

end A392629.P12160566177699602507

noncomputable section

/-- A392629: The number of coreful infinitary divisors of n that are numbers whose number of divisors is a power of 2.

Offset 1, canonical program `A392629.P12160566177699602507`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392629 (n : ℕ) : ℤ :=
  (A392629.P12160566177699602507.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392629.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392638.P10015609340432045962

`ogf(1/(1-8x+28x^2-56x^3+70x^4-58x^5+36x^6-20x^7+9x^8-2x^9+x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392638.P10015609340432045962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, 28, -56, 70, -58, 36, -20, 9, -2, 1] n

end

end A392638.P10015609340432045962

noncomputable section

/-- A392638: Expansion of 1 / ((1-x)^4 - x^5)^2.

Offset 0, canonical program `A392638.P10015609340432045962`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-56x^3+70x^4-58x^5+36x^6-20x^7+9x^8-2x^9+x^10))` (program `A392638.P10015609340432045962`, by `A392638.P10015609340432045962.correct`). Lean does not check the parsing of the name. -/
def A392638 (n : ℕ) : ℤ :=
  A392638.P10015609340432045962.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+28x^2-56x^3+70x^4-58x^5+36x^6-20x^7+9x^8-2x^9+x^10))` (program `A392638.P10015609340432045962`, by `A392638.P10015609340432045962.correct`). Lean does not check the parsing of the name. -/
def A392638.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392639.P10577787061775212603

`ogf(1/(1-10x+45x^2-120x^3+210x^4-254x^5+220x^6-140x^7+65x^8-20x^9+4x^10))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392639.P10577787061775212603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 45, -120, 210, -254, 220, -140, 65, -20, 4] n

end

end A392639.P10577787061775212603

noncomputable section

/-- A392639: Expansion of 1 / ((1-x)^5 - x^5)^2.

Offset 0, canonical program `A392639.P10577787061775212603`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-120x^3+210x^4-254x^5+220x^6-140x^7+65x^8-20x^9+4x^10))` (program `A392639.P10577787061775212603`, by `A392639.P10577787061775212603.correct`). Lean does not check the parsing of the name. -/
def A392639 (n : ℕ) : ℤ :=
  A392639.P10577787061775212603.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+45x^2-120x^3+210x^4-254x^5+220x^6-140x^7+65x^8-20x^9+4x^10))` (program `A392639.P10577787061775212603`, by `A392639.P10577787061775212603.correct`). Lean does not check the parsing of the name. -/
def A392639.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392640.P5392647721671546046

`∑{#}[floor(n/3), C(2*#, #)*C(n+#+1, n-3*#)]`
-/

namespace A392640.P5392647721671546046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose (n + k + 1) ((n : ℤ) - (3 * k : ℤ)).toNat

end

end A392640.P5392647721671546046

noncomputable section

/-- A392640: Expansion of 1 / sqrt((1-x)^4 - 4*x^3).

Offset 0, canonical program `A392640.P5392647721671546046`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392640 (n : ℕ) : ℤ :=
  (A392640.P5392647721671546046.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392640.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392641.P6956186659486428912

`∑{#}[n, C(2*#, #)*C(n+5*#+2, n-#)]`
-/

namespace A392641.P6956186659486428912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * k) k * Nat.choose (n + 5 * k + 2) ((n : ℤ) - (k : ℤ)).toNat

end

end A392641.P6956186659486428912

noncomputable section

/-- A392641: Expansion of 1 / sqrt((1-x)^6 - 4*x).

Offset 0, canonical program `A392641.P6956186659486428912`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392641 (n : ℕ) : ℤ :=
  (A392641.P6956186659486428912.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392641.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392642.P9729174689907320710

`∑{#}[floor(n/2), C(2*#, #)*C(n+4*#+2, n-2*#)]`
-/

namespace A392642.P9729174689907320710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose (n + 4 * k + 2) ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A392642.P9729174689907320710

noncomputable section

/-- A392642: Expansion of 1 / sqrt((1-x)^6 - 4*x^2).

Offset 0, canonical program `A392642.P9729174689907320710`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392642 (n : ℕ) : ℤ :=
  (A392642.P9729174689907320710.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392642.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392643.P9522534899783447384

`∑{#}[floor(n/3), C(2*#, #)*C(n+3*#+2, n-3*#)]`
-/

namespace A392643.P9522534899783447384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose (n + 3 * k + 2) ((n : ℤ) - (3 * k : ℤ)).toNat

end

end A392643.P9522534899783447384

noncomputable section

/-- A392643: Expansion of 1 / sqrt((1-x)^6 - 4*x^3).

Offset 0, canonical program `A392643.P9522534899783447384`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392643 (n : ℕ) : ℤ :=
  (A392643.P9522534899783447384.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392643.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392673.P11556232002476771981

`∑{#}[floor(n/2), C(#+1, 3*n-6*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392673.P11556232002476771981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (k + 1) ((3 * n : ℤ) - (6 * k : ℤ) + 1).toNat

end

end A392673.P11556232002476771981

noncomputable section

/-- A392673: a(n) = Sum_{k=0..floor(n/2)} binomial(k+1,3*n-6*k+1).

Offset 0, canonical program `A392673.P11556232002476771981`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+1, 3*n-6*#+1)]` (program `A392673.P11556232002476771981`, by `A392673.P11556232002476771981.correct`). Lean does not check the parsing of the name. -/
def A392673 (n : ℕ) : ℤ :=
  (A392673.P11556232002476771981.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+1, 3*n-6*#+1)]` (program `A392673.P11556232002476771981`, by `A392673.P11556232002476771981.correct`). Lean does not check the parsing of the name. -/
def A392673.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392674.P8466740983070971275

`∑{#}[floor(3*n/8), C(#+1, 3*n-8*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392674.P8466740983070971275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 8⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (k + 1) ((3 * n : ℤ) - (8 * k : ℤ)).toNat

end

end A392674.P8466740983070971275

noncomputable section

/-- A392674: a(n) = Sum_{k=0..floor(3*n/8)} binomial(k+1,3*n-8*k).

Offset 0, canonical program `A392674.P8466740983070971275`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/8), C(#+1, 3*n-8*#)]` (program `A392674.P8466740983070971275`, by `A392674.P8466740983070971275.correct`). Lean does not check the parsing of the name. -/
def A392674 (n : ℕ) : ℤ :=
  (A392674.P8466740983070971275.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(3*n/8), C(#+1, 3*n-8*#)]` (program `A392674.P8466740983070971275`, by `A392674.P8466740983070971275.correct`). Lean does not check the parsing of the name. -/
def A392674.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392675.P9539407073975298496

`∑{#}[floor(n/3), C(#+1, 3*n-9*#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392675.P9539407073975298496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (k + 1) ((3 * n : ℤ) - (9 * k : ℤ) + 1).toNat

end

end A392675.P9539407073975298496

noncomputable section

/-- A392675: a(n) = Sum_{k=0..floor(n/3)} binomial(k+1,3*n-9*k+1).

Offset 0, canonical program `A392675.P9539407073975298496`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(#+1, 3*n-9*#+1)]` (program `A392675.P9539407073975298496`, by `A392675.P9539407073975298496.correct`). Lean does not check the parsing of the name. -/
def A392675 (n : ℕ) : ℤ :=
  (A392675.P9539407073975298496.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(#+1, 3*n-9*#+1)]` (program `A392675.P9539407073975298496`, by `A392675.P9539407073975298496.correct`). Lean does not check the parsing of the name. -/
def A392675.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392782.P7874202101078099020

`comp[3*a(n-3)]` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A392782.P7874202101078099020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2, 4] fun n f1 =>
  3 * f1 (n - 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A392782.P7874202101078099020

noncomputable section

/-- A392782: Complement of A000792.

Offset 1, canonical program `A392782.P7874202101078099020`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392782 (n : ℕ) : ℤ :=
  (A392782.P7874202101078099020.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392782.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392807.P3043267967174591191

`∑[a(n-2)+4]-(a(n-1)+a(n-2))` with `a(0)=3, a(1)=3`
-/

namespace A392807.P3043267967174591191
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3] fun n f1 =>
  f1 (n - 2) + 4

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 3] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (a (n - 1) + a (n - 2))

end

end A392807.P3043267967174591191

noncomputable section

/-- A392807: Number of plane partitions of n with 3 parts.

Offset 3, canonical program `A392807.P3043267967174591191`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392807 (n : ℕ) : ℤ :=
  A392807.P3043267967174591191.a (n - 3)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392807.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392814.P8950680628207234601

`∑{p}[n+1, #%val(n+1, #)]`
-/

namespace A392814.P8950680628207234601
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p % SequenceMachineLib.valuation (n + 1) p

end

end A392814.P8950680628207234601

noncomputable section

/-- A392814: Additive with a(p^e) = p mod e.

Offset 1, canonical program `A392814.P8950680628207234601`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392814 (n : ℕ) : ℤ :=
  (A392814.P8950680628207234601.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A392814.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A392834.P6839175613878818088

`ogf((1+x+2x^3+x^5-2x^6-x^7+x^10-x^11)/(1-x-x^2+x^4+x^5-x^6))`
-/

namespace A392834.P6839175613878818088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 2, 0, 1, -2, -1, 0, 0, 1, -1] [1, -1, -1, 0, 1, 1, -1] n

end

end A392834.P6839175613878818088

noncomputable section

/-- A392834: Time taken to get n people from one side of a bridge to the other where (a) the only flashlight must be carried when crossing; (b) at most three people may cross at the same time; (c) a group crosses at the speed of the slowest member; and (d) the k-th person requires k seconds to cross the bridge.

Offset 1, canonical program `A392834.P6839175613878818088`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392834 (n : ℕ) : ℤ :=
  A392834.P6839175613878818088.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392834.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392837.P5172730101375875008

`18*a(n-1)-64*a(n-2)+72*a(n-3)-16*a(n-4)` with `a(0)=1, a(1)=3, a(2)=30, a(3)=412`
-/

namespace A392837.P5172730101375875008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 30, 412] fun n a =>
  18 * a (n - 1) - 64 * a (n - 2) + 72 * a (n - 3) - 16 * a (n - 4)

end

end A392837.P5172730101375875008

noncomputable section

/-- A392837: a(n) = 2^(n-1)*(L(4*n + 1) + 9 - 5*n)/5, where L(n) = A000032(n).

Offset 0, canonical program `A392837.P5172730101375875008`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392837 (n : ℕ) : ℤ :=
  A392837.P5172730101375875008.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392837.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392838.P15727283444503708815

`9*a(n-1)-16*a(n-2)+9*a(n-3)-a(n-4)` with `a(0)=0, a(1)=3, a(2)=17, a(3)=107`
-/

namespace A392838.P15727283444503708815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 17, 107] fun n a =>
  9 * a (n - 1) - 16 * a (n - 2) + 9 * a (n - 3) - a (n - 4)

end

end A392838.P15727283444503708815

noncomputable section

/-- A392838: a(n) = (F(4*n + 3) - F(4*n - 1) + 5*n - 1)/5, where F(n) = A000045(n).

Offset 0, canonical program `A392838.P15727283444503708815`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392838 (n : ℕ) : ℤ :=
  A392838.P15727283444503708815.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392838.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392839.P14156472917058135261

`9*a(n-1)-16*a(n-2)+9*a(n-3)-a(n-4)` with `a(0)=2, a(1)=3, a(2)=15, a(3)=103`
-/

namespace A392839.P14156472917058135261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 15, 103] fun n a =>
  9 * a (n - 1) - 16 * a (n - 2) + 9 * a (n - 3) - a (n - 4)

end

end A392839.P14156472917058135261

noncomputable section

/-- A392839: a(n) = (F(4*n + 3) - F(4*n - 1) - 5*n + 9)/5, where F(n) = A000045(n).

Offset 0, canonical program `A392839.P14156472917058135261`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392839 (n : ℕ) : ℤ :=
  A392839.P14156472917058135261.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392839.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392844.P4021648935066291138

`8*(n+1)^3-12*(n+1)+5`
-/

namespace A392844.P4021648935066291138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * (n + 1) ^ 3 : ℤ) - (12 * (n + 1) : ℤ) + 5

end

end A392844.P4021648935066291138

noncomputable section

/-- A392844: Stellated octahemioctahedral numbers.

Offset 1, canonical program `A392844.P4021648935066291138`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392844 (n : ℕ) : ℤ :=
  A392844.P4021648935066291138.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392844.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392884.P5211202424227521369

`8*(n+3)²+2*(n+3)+2`
-/

namespace A392884.P5211202424227521369
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * (n + 3) ^ 2 + 2 * (n + 3) + 2

end

end A392884.P5211202424227521369

noncomputable section

/-- A392884: a(n) is the minimum total surface area of four-element sets of distinct integer-sided cuboids that fill an n X n X n cube.

Offset 3, canonical program `A392884.P5211202424227521369`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392884 (n : ℕ) : ℤ :=
  (A392884.P5211202424227521369.a (n - 3) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392884.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392898.P13758147942873924454

`a(n-1)+a(n-2)+n!` with `a(0)=0, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A392898.P13758147942873924454
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (n - 2) + Nat.factorial n

end

end A392898.P13758147942873924454

noncomputable section

/-- A392898: a(n) = a(n-1) + a(n-2) + n! with a(0)=0, a(1)=1.

Offset 0, canonical program `A392898.P13758147942873924454`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n!` (program `A392898.P13758147942873924454`, by `A392898.P13758147942873924454.correct`). Lean does not check the parsing of the name. -/
def A392898 (n : ℕ) : ℤ :=
  (A392898.P13758147942873924454.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n!` (program `A392898.P13758147942873924454`, by `A392898.P13758147942873924454.correct`). Lean does not check the parsing of the name. -/
def A392898.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A392899.P12394355961179912852

`ogf((x+x^2+3x^3-x^4-3x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A392899.P12394355961179912852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 3, -1, -3] [1, 0, -3, 0, 3, 0, -1] n

end

end A392899.P12394355961179912852

noncomputable section

/-- A392899: Number of bipartite complete simple games with a maximum number of minimal winning pairs.

Offset 1, canonical program `A392899.P12394355961179912852`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392899 (n : ℕ) : ℤ :=
  A392899.P12394355961179912852.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392899.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392976.P10162842965580127839

`1/(n+1)*∑{#}[floor(n/2), C(2*n-2*#, n)*C(4*n-3*#+1, #)]`
-/

namespace A392976.P10162842965580127839
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (2 * k : ℤ)).toNat n * Nat.choose ((4 * n : ℤ) - (3 * k : ℤ) + 1).toNat k : ℕ) : ℚ)

end

end A392976.P10162842965580127839

noncomputable section

/-- A392976: Expansion of (1/x) * Series_Reversion( x * ((1-x^2)^2 - x) ).

Offset 0, canonical program `A392976.P10162842965580127839`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392976 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A392976.P10162842965580127839.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392976.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392977.P17217164796040475055

`1/(n+1)*∑{#}[floor(n/2), C(2*n-2*#, n)*C(6*n-5*#+2, #)]`
-/

namespace A392977.P17217164796040475055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (2 * k : ℤ)).toNat n * Nat.choose ((6 * n : ℤ) - (5 * k : ℤ) + 2).toNat k : ℕ) : ℚ)

end

end A392977.P17217164796040475055

noncomputable section

/-- A392977: Expansion of (1/x) * Series_Reversion( x * ((1-x^2)^3 - x) ).

Offset 0, canonical program `A392977.P17217164796040475055`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392977 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A392977.P17217164796040475055.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392977.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392978.P9827038730211455295

`1/(n+1)*∑{#}[floor(n/3), C(2*n-3*#, n)*C(4*n-5*#+1, #)]`
-/

namespace A392978.P9827038730211455295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (3 * k : ℤ)).toNat n * Nat.choose ((4 * n : ℤ) - (5 * k : ℤ) + 1).toNat k : ℕ) : ℚ)

end

end A392978.P9827038730211455295

noncomputable section

/-- A392978: Expansion of (1/x) * Series_Reversion( x * ((1-x^3)^2 - x) ).

Offset 0, canonical program `A392978.P9827038730211455295`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392978 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A392978.P9827038730211455295.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392978.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392979.P2917161863845140268

`1/(n+1)*∑{#}[floor(n/3), C(2*n-3*#, n)*C(6*n-8*#+2, #)]`
-/

namespace A392979.P2917161863845140268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose ((2 * n : ℤ) - (3 * k : ℤ)).toNat n * Nat.choose ((6 * n : ℤ) - (8 * k : ℤ) + 2).toNat k : ℕ) : ℚ)

end

end A392979.P2917161863845140268

noncomputable section

/-- A392979: Expansion of (1/x) * Series_Reversion( x * ((1-x^3)^3 - x) ).

Offset 0, canonical program `A392979.P2917161863845140268`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392979 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A392979.P2917161863845140268.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392979.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A392999.P17423739369096865537

`n!*∑{#}[floor(n/2), (n-#+1)^(n-2*#-1)*C(n, #)/(n-2*#)!]`
-/

namespace A392999.P17423739369096865537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ) + 1 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) - 1 : ℤ) * (Nat.choose n k : ℚ) / (Nat.factorial ((n : ℤ) - (2 * k : ℤ)).toNat : ℚ))

end

end A392999.P17423739369096865537

noncomputable section

/-- A392999: Expansion of e.g.f. (1/x) * Series_Reversion( x/(exp(x) + x^2) ).

Offset 0, canonical program `A392999.P17423739369096865537`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392999 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A392999.P17423739369096865537.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A392999.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393003.P8008088558791318881

`n!*∑{#}[floor(n/3), (n-#+1)^(n-3*#-1)*C(n, #)/(n-3*#)!]`
-/

namespace A393003.P8008088558791318881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ) + 1 : ℚ) ^ ((n : ℤ) - (3 * k : ℤ) - 1 : ℤ) * (Nat.choose n k : ℚ) / (Nat.factorial ((n : ℤ) - (3 * k : ℤ)).toNat : ℚ))

end

end A393003.P8008088558791318881

noncomputable section

/-- A393003: Expansion of e.g.f. (1/x) * Series_Reversion( x/(exp(x) + x^3) ).

Offset 0, canonical program `A393003.P8008088558791318881`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393003 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393003.P8008088558791318881.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393003.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393011.P16048391216167990832

`C(7*n, 2*n)`
-/

namespace A393011.P16048391216167990832
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (7 * n) (2 * n)

end

end A393011.P16048391216167990832

noncomputable section

/-- A393011: a(n) = (7*n)!/((5*n)!*(2*n)!).

Offset 0, canonical program `A393011.P16048391216167990832`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393011 (n : ℕ) : ℤ :=
  (A393011.P16048391216167990832.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393011.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393073.P2538012477291526266

`2*a(n-1)+a(n-2)-3*a(n-4)-2*a(n-5)-a(n-6)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=3`
-/

namespace A393073.P2538012477291526266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 1, 3] fun n a =>
  2 * a (n - 1) + a (n - 2) - 3 * a (n - 4) - 2 * a (n - 5) - a (n - 6)

end

end A393073.P2538012477291526266

noncomputable section

/-- A393073: Convolution of the two tribonacci sequences A000073 and A001590.

Offset 0, canonical program `A393073.P2538012477291526266`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393073 (n : ℕ) : ℤ :=
  A393073.P2538012477291526266.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393073.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393083.P7366525751737875840

`ogf((x^2-x^3+2x^4-x^5+x^6-2x^7+x^8)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`
-/

namespace A393083.P7366525751737875840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -1, 2, -1, 1, -2, 1] [1, -3, 3, -2, 3, -3, 1] n

end

end A393083.P7366525751737875840

noncomputable section

/-- A393083: Anarboricity of the n-triangular honeycomb rook graph.

Offset 1, canonical program `A393083.P7366525751737875840`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393083 (n : ℕ) : ℤ :=
  A393083.P7366525751737875840.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393083.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393093.P5340454546163931360

`a(n-2)+2*a(n-3)-2*a(n-5)-a(n-6)+a(n-8)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=1, a(5)=2, a(6)=4, a(7)=5`
-/

namespace A393093.P5340454546163931360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 1, 2, 4, 5] fun n a =>
  a (n - 2) + 2 * a (n - 3) - 2 * a (n - 5) - a (n - 6) + a (n - 8)

end

end A393093.P5340454546163931360

noncomputable section

/-- A393093: Group the partitions of n into 3 parts into sets whose smallest parts are equal. a(n) is the sum of the maximum values of all the middle parts in each set.

Offset 0, canonical program `A393093.P5340454546163931360`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393093 (n : ℕ) : ℤ :=
  A393093.P5340454546163931360.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393093.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393095.P8856493313611828990

`a(n-2)+2*a(n-3)-2*a(n-5)-a(n-6)+a(n-8)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=2, a(5)=2, a(6)=5, a(7)=6`
-/

namespace A393095.P8856493313611828990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 1, 2, 2, 5, 6] fun n a =>
  a (n - 2) + 2 * a (n - 3) - 2 * a (n - 5) - a (n - 6) + a (n - 8)

end

end A393095.P8856493313611828990

noncomputable section

/-- A393095: Group the partitions of n into 3 parts into sets whose smallest parts are equal. a(n) is the sum of the minimum values of all the largest parts in each set.

Offset 0, canonical program `A393095.P8856493313611828990`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393095 (n : ℕ) : ℤ :=
  A393095.P8856493313611828990.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393095.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393145.P2861122081500613122

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=15, a(4)=26, a(5)=43`
-/

namespace A393145.P2861122081500613122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 7, 15, 26, 43] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A393145.P2861122081500613122

noncomputable section

/-- A393145: Minimal voucher cost for n distinct positive integer vouchers v_1, v_2, ..., v_n, where the cost is defined as v_1 + v_1*v_2 + v_2*v_3 + ... + v_(n-1)*v_n.

Offset 1, canonical program `A393145.P2861122081500613122`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393145 (n : ℕ) : ℤ :=
  A393145.P2861122081500613122.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393145.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393148.P3807850837529091985

`ogf((1+3x-3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A393148.P3807850837529091985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3] [1, -5, 10, -10, 5, -1] n

end

end A393148.P3807850837529091985

noncomputable section

/-- A393148: Partial sums of truncated triangular pyramid numbers.

Offset 4, canonical program `A393148.P3807850837529091985`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393148 (n : ℕ) : ℤ :=
  A393148.P3807850837529091985.a (n - 4)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393148.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393175.P11782359986201862491

`ogf(x^4/(1-4x+4x^2-x^3+4x^4-4x^5))`
-/

namespace A393175.P11782359986201862491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -4, 4, -1, 4, -4] n

end

end A393175.P11782359986201862491

noncomputable section

/-- A393175: Sum of the heights of symmetric peaks over all compositions of the integer n.

Offset 0, canonical program `A393175.P11782359986201862491`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393175 (n : ℕ) : ℤ :=
  A393175.P11782359986201862491.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393175.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393177.P13344091416009787386

`ogf(x^5/(1-2x-3x^2+3x^3+6x^4+3x^5-4x^6-4x^7))`
-/

namespace A393177.P13344091416009787386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 1] [1, -2, -3, 3, 6, 3, -4, -4] n

end

end A393177.P13344091416009787386

noncomputable section

/-- A393177: Sum of the depths of symmetric valleys over all compositions of the integer n.

Offset 0, canonical program `A393177.P13344091416009787386`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393177 (n : ℕ) : ℤ :=
  A393177.P13344091416009787386.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393177.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393187.P13182081975145190387

`1+xor(1+xor(1+n, n), n)`
-/

namespace A393187.P13182081975145190387
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + Nat.xor (1 + Nat.xor (1 + n) n) n

end

end A393187.P13182081975145190387

noncomputable section

/-- A393187: a(n) = n XOR (2 * (n AND -n)) assuming a two's complement representation of negative values.

Offset 1, canonical program `A393187.P13182081975145190387`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393187 (n : ℕ) : ℤ :=
  (A393187.P13182081975145190387.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393187.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393188.P11336664658631460139

`or(n+2, n+xor(n+1, n))`
-/

namespace A393188.P11336664658631460139
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n + 2) (n + Nat.xor (n + 1) n)

end

end A393188.P11336664658631460139

noncomputable section

/-- A393188: a(n) = u(n) OR (u(n) - 1) where u(n) = n + (n AND -n) assuming a two's complement representation for negative values.

Offset 1, canonical program `A393188.P11336664658631460139`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393188 (n : ℕ) : ℤ :=
  (A393188.P11336664658631460139.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393188.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393192.P1074485609385906581

`32*(n+1)^3-72*(n+1)²+60*(n+1)-19`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393192.P1074485609385906581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (32 * (n + 1) ^ 3 : ℤ) - (72 * (n + 1) ^ 2 : ℤ) + (60 * (n + 1) : ℤ) - 19

end

end A393192.P1074485609385906581

noncomputable section

/-- A393192: a(n) = 32*n^3 - 72*n^2 + 60*n - 19.

Offset 1, canonical program `A393192.P1074485609385906581`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `32*(n+1)^3-72*(n+1)²+60*(n+1)-19` (program `A393192.P1074485609385906581`, by `A393192.P1074485609385906581.correct`). Lean does not check the parsing of the name. -/
def A393192 (n : ℕ) : ℤ :=
  A393192.P1074485609385906581.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `32*(n+1)^3-72*(n+1)²+60*(n+1)-19` (program `A393192.P1074485609385906581`, by `A393192.P1074485609385906581.correct`). Lean does not check the parsing of the name. -/
def A393192.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393210.P3107208145558068616

`2*xor(1+n, n)-1`
-/

namespace A393210.P3107208145558068616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.xor (1 + n) n : ℤ) - 1

end

end A393210.P3107208145558068616

noncomputable section

/-- A393210: Halting time for Wolfram's 2-state 2-symbol Turing machine 3626 when started with n on the tape.

Offset 1, canonical program `A393210.P3107208145558068616`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393210 (n : ℕ) : ℤ :=
  A393210.P3107208145558068616.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393210.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393214.P15248670309683618524

`∏{e}[1+n, C(#+3, 3)²]`
-/

namespace A393214.P15248670309683618524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.choose (Nat.factorization (f1 n) p + 3) 3 ^ 2

end

end A393214.P15248670309683618524

noncomputable section

/-- A393214: a(n) = d_4(n)^2, where d_4 is the 4th Piltz function (A007426).

Offset 1, canonical program `A393214.P15248670309683618524`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393214 (n : ℕ) : ℤ :=
  (A393214.P15248670309683618524.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393214.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393231.P17955154013371398717

`ogf((3x+x^2-x^3)/(1-4x+6x^2-4x^3+x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393231.P17955154013371398717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 1, -1] [1, -4, 6, -4, 1] n

end

end A393231.P17955154013371398717

noncomputable section

/-- A393231: Expansion of x^2 * (3+x-x^2) / (1-x)^4.

Offset 1, canonical program `A393231.P17955154013371398717`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3x+x^2-x^3)/(1-4x+6x^2-4x^3+x^4))` (program `A393231.P17955154013371398717`, by `A393231.P17955154013371398717.correct`). Lean does not check the parsing of the name. -/
def A393231 (n : ℕ) : ℤ :=
  A393231.P17955154013371398717.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3x+x^2-x^3)/(1-4x+6x^2-4x^3+x^4))` (program `A393231.P17955154013371398717`, by `A393231.P17955154013371398717.correct`). Lean does not check the parsing of the name. -/
def A393231.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393244.P4168664564217967721

`∑{#}[floor(n/3), C(2*#, #)*C(n, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393244.P4168664564217967721
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose n (3 * k)

end

end A393244.P4168664564217967721

noncomputable section

/-- A393244: a(n) = Sum_{k=0..floor(n/3)} binomial(2*k,k) * binomial(n,3*k).

Offset 0, canonical program `A393244.P4168664564217967721`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(2*#, #)*C(n, 3*#)]` (program `A393244.P4168664564217967721`, by `A393244.P4168664564217967721.correct`). Lean does not check the parsing of the name. -/
def A393244 (n : ℕ) : ℤ :=
  (A393244.P4168664564217967721.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(2*#, #)*C(n, 3*#)]` (program `A393244.P4168664564217967721`, by `A393244.P4168664564217967721.correct`). Lean does not check the parsing of the name. -/
def A393244.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393245.P4416118040040543713

`∑{#}[floor(n/4), C(2*#, #)*C(n, 4*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393245.P4416118040040543713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose n (4 * k)

end

end A393245.P4416118040040543713

noncomputable section

/-- A393245: a(n) = Sum_{k=0..floor(n/4)} binomial(2*k,k) * binomial(n,4*k).

Offset 0, canonical program `A393245.P4416118040040543713`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*#, #)*C(n, 4*#)]` (program `A393245.P4416118040040543713`, by `A393245.P4416118040040543713.correct`). Lean does not check the parsing of the name. -/
def A393245 (n : ℕ) : ℤ :=
  (A393245.P4416118040040543713.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*#, #)*C(n, 4*#)]` (program `A393245.P4416118040040543713`, by `A393245.P4416118040040543713.correct`). Lean does not check the parsing of the name. -/
def A393245.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393246.P6287185739706933134

`∑{#}[floor(n/4), C(2*#, #)*C(n-#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393246.P6287185739706933134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (k : ℤ)).toNat (3 * k)

end

end A393246.P6287185739706933134

noncomputable section

/-- A393246: a(n) = Sum_{k=0..floor(n/4)} binomial(2*k,k) * binomial(n-k,3*k).

Offset 0, canonical program `A393246.P6287185739706933134`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*#, #)*C(n-#, 3*#)]` (program `A393246.P6287185739706933134`, by `A393246.P6287185739706933134.correct`). Lean does not check the parsing of the name. -/
def A393246 (n : ℕ) : ℤ :=
  (A393246.P6287185739706933134.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*#, #)*C(n-#, 3*#)]` (program `A393246.P6287185739706933134`, by `A393246.P6287185739706933134.correct`). Lean does not check the parsing of the name. -/
def A393246.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393247.P9954757291140051261

`∑{#}[floor(n/5), C(2*#, #)*C(n-2*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393247.P9954757291140051261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (2 * k : ℤ)).toNat (3 * k)

end

end A393247.P9954757291140051261

noncomputable section

/-- A393247: a(n) = Sum_{k=0..floor(n/5)} binomial(2*k,k) * binomial(n-2*k,3*k).

Offset 0, canonical program `A393247.P9954757291140051261`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/5), C(2*#, #)*C(n-2*#, 3*#)]` (program `A393247.P9954757291140051261`, by `A393247.P9954757291140051261.correct`). Lean does not check the parsing of the name. -/
def A393247 (n : ℕ) : ℤ :=
  (A393247.P9954757291140051261.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/5), C(2*#, #)*C(n-2*#, 3*#)]` (program `A393247.P9954757291140051261`, by `A393247.P9954757291140051261.correct`). Lean does not check the parsing of the name. -/
def A393247.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393249.P13160133525303725470

`∑{#}[floor(n/5), C(2*#, #)*C(n-4*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393249.P13160133525303725470
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (4 * k : ℤ)).toNat k

end

end A393249.P13160133525303725470

noncomputable section

/-- A393249: a(n) = Sum_{k=0..floor(n/5)} binomial(2*k,k) * binomial(n-4*k,k).

Offset 0, canonical program `A393249.P13160133525303725470`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/5), C(2*#, #)*C(n-4*#, #)]` (program `A393249.P13160133525303725470`, by `A393249.P13160133525303725470.correct`). Lean does not check the parsing of the name. -/
def A393249 (n : ℕ) : ℤ :=
  (A393249.P13160133525303725470.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/5), C(2*#, #)*C(n-4*#, #)]` (program `A393249.P13160133525303725470`, by `A393249.P13160133525303725470.correct`). Lean does not check the parsing of the name. -/
def A393249.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393250.P1292396101563155349

`∑{#}[floor(n/6), C(2*#, #)*C(n-3*#, 3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393250.P1292396101563155349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (3 * k : ℤ)).toNat (3 * k)

end

end A393250.P1292396101563155349

noncomputable section

/-- A393250: a(n) = Sum_{k=0..floor(n/6)} binomial(2*k,k) * binomial(n-3*k,3*k).

Offset 0, canonical program `A393250.P1292396101563155349`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/6), C(2*#, #)*C(n-3*#, 3*#)]` (program `A393250.P1292396101563155349`, by `A393250.P1292396101563155349.correct`). Lean does not check the parsing of the name. -/
def A393250 (n : ℕ) : ℤ :=
  (A393250.P1292396101563155349.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/6), C(2*#, #)*C(n-3*#, 3*#)]` (program `A393250.P1292396101563155349`, by `A393250.P1292396101563155349.correct`). Lean does not check the parsing of the name. -/
def A393250.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393251.P7131175545142886393

`∑{#}[floor(n/6), C(2*#, #)*C(n-4*#, 2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393251.P7131175545142886393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (4 * k : ℤ)).toNat (2 * k)

end

end A393251.P7131175545142886393

noncomputable section

/-- A393251: a(n) = Sum_{k=0..floor(n/6)} binomial(2*k,k) * binomial(n-4*k,2*k).

Offset 0, canonical program `A393251.P7131175545142886393`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/6), C(2*#, #)*C(n-4*#, 2*#)]` (program `A393251.P7131175545142886393`, by `A393251.P7131175545142886393.correct`). Lean does not check the parsing of the name. -/
def A393251 (n : ℕ) : ℤ :=
  (A393251.P7131175545142886393.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/6), C(2*#, #)*C(n-4*#, 2*#)]` (program `A393251.P7131175545142886393`, by `A393251.P7131175545142886393.correct`). Lean does not check the parsing of the name. -/
def A393251.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393292.P12056617963115482837

`and(or(n+1, n)+1, n)+ceil(n/4)-floor(n/4)`
-/

namespace A393292.P12056617963115482837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land (Nat.lor (n + 1) n + 1) n : ℤ) + (⌈(n : ℚ) / 4⌉ - ⌊(n : ℚ) / 4⌋)

end

end A393292.P12056617963115482837

noncomputable section

/-- A393292: Number computed by Wolfram's 2-state 2-symbol Turing machine 2205 when started with n on the tape.

Offset 1, canonical program `A393292.P12056617963115482837`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393292 (n : ℕ) : ℤ :=
  A393292.P12056617963115482837.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393292.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393307.P16840033001540489795

`and(n+1, (n+2)%4+n)`
-/

namespace A393307.P16840033001540489795
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) ((n + 2) % 4 + n)

end

end A393307.P16840033001540489795

noncomputable section

/-- A393307: Number computed by Wolfram's 2-state 2-symbol Turing machine 2977 when started with n on the tape.

Offset 1, canonical program `A393307.P16840033001540489795`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393307 (n : ℕ) : ℤ :=
  (A393307.P16840033001540489795.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393307.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393313.P9944757430971594284

`∑[a(n-1)+a(floor(n/3))]` with `a(0)=1`
-/

namespace A393313.P9944757430971594284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + f1 ⌊(n : ℚ) / 3⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393313.P9944757430971594284

noncomputable section

/-- A393313: G.f. A(x) satisfies: A(x) = (1 + x + x^2)^2 * A(x^3) / (1 - x).

Offset 0, canonical program `A393313.P9944757430971594284`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2188 terms. -/
def A393313 (n : ℕ) : ℤ :=
  (A393313.P9944757430971594284.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2188 terms. -/
def A393313.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393314.P6534115869234177053

`∑[a(n-1)+a(floor(n/4))]` with `a(0)=1`
-/

namespace A393314.P6534115869234177053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + f1 ⌊(n : ℚ) / 4⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A393314.P6534115869234177053

noncomputable section

/-- A393314: G.f. A(x) satisfies: A(x) = (1 + x + x^2 + x^3)^2 * A(x^4) / (1 - x).

Offset 0, canonical program `A393314.P6534115869234177053`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2100 terms. -/
def A393314 (n : ℕ) : ℤ :=
  (A393314.P6534115869234177053.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2100 terms. -/
def A393314.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393326.P11322102043773576211

`8*a(n-1)-22*a(n-2)+24*a(n-3)-9*a(n-4)` with `a(0)=1, a(1)=15, a(2)=123, a(3)=603`
-/

namespace A393326.P11322102043773576211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 123, 603] fun n a =>
  8 * a (n - 1) - 22 * a (n - 2) + 24 * a (n - 3) - 9 * a (n - 4)

end

end A393326.P11322102043773576211

noncomputable section

/-- A393326: Number of connected induced subgraphs in the n-necklace graph.

Offset 0, canonical program `A393326.P11322102043773576211`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393326 (n : ℕ) : ℤ :=
  A393326.P11322102043773576211.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393326.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393327.P2666079404015355865

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=0, a(1)=10, a(2)=30, a(3)=63`
-/

namespace A393327.P2666079404015355865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 10, 30, 63] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A393327.P2666079404015355865

noncomputable section

/-- A393327: a(n) = (1/2)*n*(n+3)*(n+4).

Offset 0, canonical program `A393327.P2666079404015355865`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/2*n*(n+3)*(n+4)` (program `A393327.P1726746816851771471`, by `A393327.P1726746816851771471.correct`). Lean does not check the parsing of the name. -/
def A393327 (n : ℕ) : ℤ :=
  A393327.P2666079404015355865.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1/2*n*(n+3)*(n+4)` (program `A393327.P1726746816851771471`, by `A393327.P1726746816851771471.correct`). Lean does not check the parsing of the name. -/
def A393327.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393328.P534508410916098894

`ogf((4-33x+2x^2-21x^3)/(1-11x+x^2-21x^3-6x^4))`
-/

namespace A393328.P534508410916098894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -33, 2, -21] [1, -11, 1, -21, -6] n

end

end A393328.P534508410916098894

noncomputable section

/-- A393328: Number of total dominating sets in the n-necklace graph.

Offset 0, canonical program `A393328.P534508410916098894`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393328 (n : ℕ) : ℤ :=
  A393328.P534508410916098894.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393328.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393329.P16063588259219489897

`14*a(n-1)-51*a(n-2)+14*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=14`
-/

namespace A393329.P16063588259219489897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 14] fun n a =>
  14 * a (n - 1) - 51 * a (n - 2) + 14 * a (n - 3) - a (n - 4)

end

end A393329.P16063588259219489897

noncomputable section

/-- A393329: Self-convolution of the sequence b(n) = A004187(n) = F(4*n)/3, where F(n) are Fibonacci numbers.

Offset 0, canonical program `A393329.P16063588259219489897`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393329 (n : ℕ) : ℤ :=
  A393329.P16063588259219489897.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393329.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393341.P5942685347156901658

`ogf((1-4x+7x^2-2x^3+4x^4)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A393341.P5942685347156901658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 7, -2, 4] [1, -5, 9, -7, 2] n

end

end A393341.P5942685347156901658

noncomputable section

/-- A393341: Number of Cayley permutations of size n avoiding 123 and 321.

Offset 0, canonical program `A393341.P5942685347156901658`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393341 (n : ℕ) : ℤ :=
  A393341.P5942685347156901658.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393341.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393343.P5115787409294094998

`6*a(n-1)-11*a(n-2)+10*a(n-3)-2*a(n-4)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=11, a(4)=42`
-/

namespace A393343.P5115787409294094998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 11, 42] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 10 * a (n - 3) - 2 * a (n - 4)

end

end A393343.P5115787409294094998

noncomputable section

/-- A393343: Number of Cayley permutations of size n avoiding 132 and 213.

Offset 0, canonical program `A393343.P5115787409294094998`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393343 (n : ℕ) : ℤ :=
  A393343.P5115787409294094998.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393343.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393344.P18184537299585354477

`ogf((1-10x+41x^2-86x^3+96x^4-56x^5+12x^6)/(1-11x+49x^2-113x^3+142x^4-92x^5+24x^6))`
-/

namespace A393344.P18184537299585354477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10, 41, -86, 96, -56, 12] [1, -11, 49, -113, 142, -92, 24] n

end

end A393344.P18184537299585354477

noncomputable section

/-- A393344: Number of Cayley permutations of size n avoiding 123 and 231.

Offset 0, canonical program `A393344.P18184537299585354477`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393344 (n : ℕ) : ℤ :=
  A393344.P18184537299585354477.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393344.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393346.P13900380405011831716

`ogf((x+3x^2+3x^3-x^4)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`
-/

namespace A393346.P13900380405011831716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 3, -1] [1, -3, 3, -2, 3, -3, 1] n

end

end A393346.P13900380405011831716

noncomputable section

/-- A393346: Lower (1,1/3) midsequence of (n^2) and (n^3); see Comments.

Offset 0, canonical program `A393346.P13900380405011831716`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393346 (n : ℕ) : ℤ :=
  A393346.P13900380405011831716.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393346.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393347.P8817937632762201135

`ogf((2x+x^2+3x^3+x^4-x^5)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`
-/

namespace A393347.P8817937632762201135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 3, 1, -1] [1, -3, 3, -2, 3, -3, 1] n

end

end A393347.P8817937632762201135

noncomputable section

/-- A393347: Upper (1,1/3) midsequence of (n^2) and (n^3); see Comments.

Offset 0, canonical program `A393347.P8817937632762201135`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393347 (n : ℕ) : ℤ :=
  A393347.P8817937632762201135.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393347.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393348.P7676419597316792850

`64^(n+1)-(24*(n+1)+14)*14^n`
-/

namespace A393348.P7676419597316792850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (64 ^ (n + 1) : ℤ) - ((24 * (n + 1) + 14) * 14 ^ n : ℤ)

end

end A393348.P7676419597316792850

noncomputable section

/-- A393348: Number of edge cuts in the n-necklace graph.

Offset 1, canonical program `A393348.P7676419597316792850`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393348 (n : ℕ) : ℤ :=
  A393348.P7676419597316792850.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393348.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393349.P14250571841811969332

`ogf((6-25x-28x^2-51x^3-8x^4)/(1-5x-7x^2-17x^3-4x^4+8x^6))`
-/

namespace A393349.P14250571841811969332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -25, -28, -51, -8] [1, -5, -7, -17, -4, 0, 8] n

end

end A393349.P14250571841811969332

noncomputable section

/-- A393349: Number of irredundant sets in the n-necklace graph.

Offset 0, canonical program `A393349.P14250571841811969332`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393349 (n : ℕ) : ℤ :=
  A393349.P14250571841811969332.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393349.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393352.P14271255893120476876

`∑{#}[n-1, 2^gcd(#+1, n)]/2-(n-1)`
-/

namespace A393352.P14271255893120476876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ Nat.gcd (k + 1) n : ℕ) : ℚ) / 2 - ((n : ℤ) - 1 : ℚ)

end

end A393352.P14271255893120476876

noncomputable section

/-- A393352: Number of circular parking functions of length n avoiding the patterns 123 and 132.

Offset 0, canonical program `A393352.P14271255893120476876`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393352 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393352.P14271255893120476876.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393352.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393382.P1849362086677719438

`2*a(n-1)+a(floor(n/3))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393382.P1849362086677719438
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + a ⌊(n : ℚ) / 3⌋.toNat

end

end A393382.P1849362086677719438

noncomputable section

/-- A393382: a(0) = 1; a(n) = 2 * a(n-1) + a(floor(n/3)).

Offset 0, canonical program `A393382.P1849362086677719438`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(floor(n/3))` (program `A393382.P1849362086677719438`, by `A393382.P1849362086677719438.correct`). Lean does not check the parsing of the name. -/
def A393382 (n : ℕ) : ℤ :=
  (A393382.P1849362086677719438.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+a(floor(n/3))` (program `A393382.P1849362086677719438`, by `A393382.P1849362086677719438.correct`). Lean does not check the parsing of the name. -/
def A393382.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393384.P9696780041643210683

`a(n-1)+2*a(floor(n/3))` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393384.P9696780041643210683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * a ⌊(n : ℚ) / 3⌋.toNat

end

end A393384.P9696780041643210683

noncomputable section

/-- A393384: a(0) = 1; a(n) = a(n-1) + 2 * a(floor(n/3)).

Offset 0, canonical program `A393384.P9696780041643210683`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*a(floor(n/3))` (program `A393384.P9696780041643210683`, by `A393384.P9696780041643210683.correct`). Lean does not check the parsing of the name. -/
def A393384 (n : ℕ) : ℤ :=
  (A393384.P9696780041643210683.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*a(floor(n/3))` (program `A393384.P9696780041643210683`, by `A393384.P9696780041643210683.correct`). Lean does not check the parsing of the name. -/
def A393384.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393385.P2107325569529261320

`7*a(n-1)+10*a(n-2)+6*a(n-3)` with `a(0)=3, a(1)=7, a(2)=69`
-/

namespace A393385.P2107325569529261320
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 7, 69] fun n a =>
  7 * a (n - 1) + 10 * a (n - 2) + 6 * a (n - 3)

end

end A393385.P2107325569529261320

noncomputable section

/-- A393385: Number of minimal edge covers in the n-necklace graph.

Offset 0, canonical program `A393385.P2107325569529261320`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393385 (n : ℕ) : ℤ :=
  (A393385.P2107325569529261320.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393385.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393414.P10739002018828388705

`a(n-1)+a(n-2)` with `a(0)=29, a(1)=21`
-/

namespace A393414.P10739002018828388705
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [29, 21] fun n a =>
  a (n - 1) + a (n - 2)

end

end A393414.P10739002018828388705

noncomputable section

/-- A393414: Fibonacci sequence beginning 29, 21.

Offset 0, canonical program `A393414.P10739002018828388705`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A393414.anchor : A393414 0 = 29 ∧ A393414 1 = 21 ∧ ∀ n, A393414 (n + 2) = A393414 (n + 1) + A393414 n` in `Proof.A393.A393414`. -/
def A393414 (n : ℕ) : ℤ :=
  (A393414.P10739002018828388705.a n : ℤ)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A393414.anchor : A393414 0 = 29 ∧ A393414 1 = 21 ∧ ∀ n, A393414 (n + 2) = A393414 (n + 1) + A393414 n` in `Proof.A393.A393414`. -/
def A393414.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393441.P3618720708825274761

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=7, a(3)=34, a(4)=109`
-/

namespace A393441.P3618720708825274761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7, 34, 109] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A393441.P3618720708825274761

noncomputable section

/-- A393441: a(n) = (n^4-n^3+2*n^2-2*n+2)/2.

Offset 0, canonical program `A393441.P3618720708825274761`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^4-n^3+2*n²-2*n+2)/2` (program `A393441.P818760732443974118`, by `A393441.P818760732443974118.correct`). Lean does not check the parsing of the name. -/
def A393441 (n : ℕ) : ℤ :=
  A393441.P3618720708825274761.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^4-n^3+2*n²-2*n+2)/2` (program `A393441.P818760732443974118`, by `A393441.P818760732443974118.correct`). Lean does not check the parsing of the name. -/
def A393441.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393448.P18083745715759526505

`3*n²-2*n+1+floor(n²/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393448.P18083745715759526505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n ^ 2 : ℤ) - (2 * n : ℤ) + 1 + ⌊(n ^ 2 : ℚ) / 4⌋

end

end A393448.P18083745715759526505

noncomputable section

/-- A393448: a(n) = 3*n^2-2*n+1+floor(n^2/4).

Offset 0, canonical program `A393448.P18083745715759526505`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n²-2*n+1+floor(n²/4)` (program `A393448.P18083745715759526505`, by `A393448.P18083745715759526505.correct`). Lean does not check the parsing of the name. -/
def A393448 (n : ℕ) : ℤ :=
  A393448.P18083745715759526505.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n²-2*n+1+floor(n²/4)` (program `A393448.P18083745715759526505`, by `A393448.P18083745715759526505.correct`). Lean does not check the parsing of the name. -/
def A393448.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393462.P14357271521486875665

`ogf((6x+38x^2+56x^3+38x^4+6x^5)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`
-/

namespace A393462.P14357271521486875665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 38, 56, 38, 6] [1, -2, -1, 4, -1, -2, 1] n

end

end A393462.P14357271521486875665

noncomputable section

/-- A393462: Wiener index of the n-necklace graph.

Offset 0, canonical program `A393462.P14357271521486875665`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393462 (n : ℕ) : ℤ :=
  A393462.P14357271521486875665.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393462.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393464.P6727666420595507354

`4*a(n-2)-4*a(n-4)` with `a(0)=4, a(1)=4, a(2)=24, a(3)=8`
-/

namespace A393464.P6727666420595507354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 4, 24, 8] fun n a =>
  4 * a (n - 2) - 4 * a (n - 4)

end

end A393464.P6727666420595507354

noncomputable section

/-- A393464: Number of maximum independent vertex sets and minimum vertex covers in the n-necklace graph.

Offset 1, canonical program `A393464.P6727666420595507354`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393464 (n : ℕ) : ℤ :=
  A393464.P6727666420595507354.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393464.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393467.P17519665630155933077

`ogf((6+4x-8x^2+67x^3-32x^4+148x^5+32x^6+204x^7+32x^8)/(1-2x^2-8x^4+16x^6+16x^8-32x^10))`
-/

namespace A393467.P17519665630155933077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 4, -8, 67, -32, 148, 32, 204, 32] [1, 0, -2, 0, -8, 0, 16, 0, 16, 0, -32] n

end

end A393467.P17519665630155933077

noncomputable section

/-- A393467: Number of maximum irredundant sets in the n-necklace graph.

Offset 0, canonical program `A393467.P17519665630155933077`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393467 (n : ℕ) : ℤ :=
  A393467.P17519665630155933077.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393467.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393468.P14913903294309606379

`ogf((6-20x+12x^2-33x^3+12x^4-16x^5)/(1-4x+3x^2-11x^3+6x^4-16x^5+8x^6))`
-/

namespace A393468.P14913903294309606379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -20, 12, -33, 12, -16] [1, -4, 3, -11, 6, -16, 8] n

end

end A393468.P14913903294309606379

noncomputable section

/-- A393468: Number of minimal dominating sets in the n-necklace graph.

Offset 0, canonical program `A393468.P14913903294309606379`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393468 (n : ℕ) : ℤ :=
  A393468.P14913903294309606379.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393468.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393478.P11225261868587834319

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=54, a(1)=81, a(2)=138, a(3)=247, a(4)=462`
-/

namespace A393478.P11225261868587834319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [54, 81, 138, 247, 462] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A393478.P11225261868587834319

noncomputable section

/-- A393478: Number of mutual-visibility sets in the n-Plummer-Toft graph.

Offset 1, canonical program `A393478.P11225261868587834319`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393478 (n : ℕ) : ℤ :=
  A393478.P11225261868587834319.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393478.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393491.P8763384277315277761

`∏{e}[1+n, round(#/3)]`
-/

namespace A393491.P8763384277315277761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.roundAway ((Nat.factorization (f1 n) p : ℚ) / 3)

end

end A393491.P8763384277315277761

noncomputable section

/-- A393491: Multiplicative sequence a(n) with a(p^e) = floor((e+1)/3) for prime p and e > 0.

Offset 1, canonical program `A393491.P8763384277315277761`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393491 (n : ℕ) : ℤ :=
  A393491.P8763384277315277761.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393491.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393503.P6505207234571918308

`ogf((30+68x-290x^2)/(1-10x+33x^2-40x^3+16x^4))`
-/

namespace A393503.P6505207234571918308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [30, 68, -290] [1, -10, 33, -40, 16] n

end

end A393503.P6505207234571918308

noncomputable section

/-- A393503: Number of paths in the n-necklace graph.

Offset 1, canonical program `A393503.P6505207234571918308`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393503 (n : ℕ) : ℤ :=
  A393503.P6505207234571918308.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393503.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393512.P6697239211401130408

`((2*n)^(2*n+1)+1)/(2*n+1)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393512.P6697239211401130408
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ (2 * n + 1) + 1 : ℚ) / ((2 * n + 1) ^ 2 : ℚ)

end

end A393512.P6697239211401130408

noncomputable section

/-- A393512: a(n) = ((2n)^(2n + 1) + 1)/(2n + 1)^2.

Offset 0, canonical program `A393512.P6697239211401130408`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393512 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393512.P6697239211401130408.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393512.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393521.P11856683872335860408

`ogf((4+6x+34x^2+30x^3-32x^4+48x^5+732x^6-80x^7+64x^8-288x^9+432x^10-160x^11)/(1-12x^4+48x^8-64x^12))`
-/

namespace A393521.P11856683872335860408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 6, 34, 30, -32, 48, 732, -80, 64, -288, 432, -160] [1, 0, 0, 0, -12, 0, 0, 0, 48, 0, 0, 0, -64] n

end

end A393521.P11856683872335860408

noncomputable section

/-- A393521: Number of minimum total dominating sets in the n-necklace graph.

Offset 0, canonical program `A393521.P11856683872335860408`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393521 (n : ℕ) : ℤ :=
  A393521.P11856683872335860408.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393521.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393527.P16726123125678932425

`ogf((1+x-3x^2-x^3+3x^4-x^5-x^6+x^7)/(1-4x^2+x^4))`
-/

namespace A393527.P16726123125678932425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, -1, 3, -1, -1, 1] [1, 0, -4, 0, 1] n

end

end A393527.P16726123125678932425

noncomputable section

/-- A393527: a(0) = a(1) = a(2) = 1; thereafter odd indexed terms are the sum of the last 3 terms and even indexed terms are the sum of all previous terms.

Offset 0, canonical program `A393527.P16726123125678932425`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393527 (n : ℕ) : ℤ :=
  A393527.P16726123125678932425.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393527.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393532.P15979102273837115022

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=10, a(4)=22, a(5)=39`
-/

namespace A393532.P15979102273837115022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 10, 22, 39] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A393532.P15979102273837115022

noncomputable section

/-- A393532: The difference between the maximum and minimum voucher costs for n distinct positive integer vouchers v_1, v_2, ..., v_n, where the cost is defined as v_1 + v_1*v_2 + v_2*v_3 + ... + v_(n-1)*v_n.

Offset 1, canonical program `A393532.P15979102273837115022`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393532 (n : ℕ) : ℤ :=
  A393532.P15979102273837115022.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393532.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393548.P262370244966247609

`(4^(n+1)-1)^3+3*(4^(n+1)-1-(n+1))²`
-/

namespace A393548.P262370244966247609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((4 ^ (n + 1) : ℤ) - 1) ^ 3 + 3 * ((4 ^ (n + 1) : ℤ) - 1 - (n + 1 : ℤ)) ^ 2

end

end A393548.P262370244966247609

noncomputable section

/-- A393548: Number of total dominating sets in K_{2n,2n,2n} minus a perfect matching.

Offset 1, canonical program `A393548.P262370244966247609`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393548 (n : ℕ) : ℤ :=
  A393548.P262370244966247609.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393548.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393553.P4582885726841251083

`3*((n+1)²+n+1-4^(n+1)*(n+2))+64^(n+1)+5`
-/

namespace A393553.P4582885726841251083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (((n + 1) ^ 2 + (n + 1) : ℤ) - (4 ^ (n + 1) * (n + 2) : ℤ)) + (64 ^ (n + 1) : ℤ) + 5

end

end A393553.P4582885726841251083

noncomputable section

/-- A393553: Number of dominating sets in K_{2n,2n,2n} minus a perfect matching.

Offset 1, canonical program `A393553.P4582885726841251083`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393553 (n : ℕ) : ℤ :=
  A393553.P4582885726841251083.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393553.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393554.P3613193048623243114

`ogf(1/(1-x^2-2x^3-x^4+2x^5+2x^6+2x^7-x^8-2x^9-x^10+x^12))`
-/

namespace A393554.P3613193048623243114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, -2, -1, 2, 2, 2, -1, -2, -1, 0, 1] n

end

end A393554.P3613193048623243114

noncomputable section

/-- A393554: Number of ways, up to rotations and reflections, to distribute n guards on the corners and walls of an equilateral triangle castle so that each wall has an equal number of guards.

Offset 0, canonical program `A393554.P3613193048623243114`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393554 (n : ℕ) : ℤ :=
  A393554.P3613193048623243114.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393554.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393601.P15025958368521840646

`1/(n+1)*∑{#}[floor(n/2), C(3*n+3, #)*C(3*n+3, n-2*#)]`
-/

namespace A393601.P15025958368521840646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * n + 3) k * Nat.choose (3 * n + 3) ((n : ℤ) - (2 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A393601.P15025958368521840646

noncomputable section

/-- A393601: Expansion of (1/x) * Series_Reversion( x / ((1+x)^3 * (1+x^2)^3) ).

Offset 0, canonical program `A393601.P15025958368521840646`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393601 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393601.P15025958368521840646.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393601.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393642.P4112295005522346804

`Δ[C(n, 2)^5]`
-/

namespace A393642.P4112295005522346804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A393642.P4112295005522346804

noncomputable section

/-- A393642: First differences of fifth powers of triangular numbers.

Offset 0, canonical program `A393642.P4112295005522346804`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393642 (n : ℕ) : ℤ :=
  A393642.P4112295005522346804.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393642.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393655.P8117864334474351213

`3^n*(16*(n+3)-13)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393655.P8117864334474351213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ((16 * (n + 3) : ℤ) - 13)

end

end A393655.P8117864334474351213

noncomputable section

/-- A393655: Total number of descents over all paths from a fixed vertex on level 2*(n+1) to level 1 in the 3-Bratteli diagram, a(n) = 3^(n-3)*(16*n-13), n>=3.

Offset 3, canonical program `A393655.P8117864334474351213`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(16*(n+3)-13)` (program `A393655.P8117864334474351213`, by `A393655.P8117864334474351213.correct`). Lean does not check the parsing of the name. -/
def A393655 (n : ℕ) : ℤ :=
  A393655.P8117864334474351213.a (n - 3)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(16*(n+3)-13)` (program `A393655.P8117864334474351213`, by `A393655.P8117864334474351213.correct`). Lean does not check the parsing of the name. -/
def A393655.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393656.P8895218338482953258

`1/(n+1)*∑{#}[floor(n/4), C(2*n+#+1, #)*C(2*n+2, n-4*#)]`
-/

namespace A393656.P8895218338482953258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * n + k + 1) k * Nat.choose (2 * n + 2) ((n : ℤ) - (4 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A393656.P8895218338482953258

noncomputable section

/-- A393656: Expansion of (1/x) * Series_Reversion( x * ( Sum_{k=0..3} (-x)^k )^2 ).

Offset 0, canonical program `A393656.P8895218338482953258`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393656 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393656.P8895218338482953258.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393656.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393657.P17394137928593861308

`1/(n+1)*∑{#}[floor(n/4), C(3*n+#+2, #)*C(3*n+3, n-4*#)]`
-/

namespace A393657.P17394137928593861308
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * n + k + 2) k * Nat.choose (3 * n + 3) ((n : ℤ) - (4 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A393657.P17394137928593861308

noncomputable section

/-- A393657: Expansion of (1/x) * Series_Reversion( x * ( Sum_{k=0..3} (-x)^k )^3 ).

Offset 0, canonical program `A393657.P17394137928593861308`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393657 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393657.P17394137928593861308.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393657.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393658.P10375454949551094657

`1/(n+1)*∑{#}[floor(n/6), C(n+#, #)*C(n+1, n-6*#)]`
-/

namespace A393658.P10375454949551094657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + k) k * Nat.choose (n + 1) ((n : ℤ) - (6 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A393658.P10375454949551094657

noncomputable section

/-- A393658: Expansion of (1/x) * Series_Reversion( x * ( Sum_{k=0..5} (-x)^k ) ).

Offset 0, canonical program `A393658.P10375454949551094657`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393658 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393658.P10375454949551094657.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393658.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393659.P2258393149270232790

`1/(n+1)*∑{#}[floor(n/6), C(2*n+#+1, #)*C(2*n+2, n-6*#)]`
-/

namespace A393659.P2258393149270232790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * n + k + 1) k * Nat.choose (2 * n + 2) ((n : ℤ) - (6 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A393659.P2258393149270232790

noncomputable section

/-- A393659: Expansion of (1/x) * Series_Reversion( x * ( Sum_{k=0..5} (-x)^k )^2 ).

Offset 0, canonical program `A393659.P2258393149270232790`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393659 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393659.P2258393149270232790.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393659.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393660.P5547733186230278812

`1/(n+1)*∑{#}[floor(n/6), C(3*n+#+2, #)*C(3*n+3, n-6*#)]`
-/

namespace A393660.P5547733186230278812
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 6⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (3 * n + k + 2) k * Nat.choose (3 * n + 3) ((n : ℤ) - (6 * k : ℤ)).toNat : ℕ) : ℚ)

end

end A393660.P5547733186230278812

noncomputable section

/-- A393660: Expansion of (1/x) * Series_Reversion( x * ( Sum_{k=0..5} (-x)^k )^3 ).

Offset 0, canonical program `A393660.P5547733186230278812`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393660 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393660.P5547733186230278812.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393660.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393661.P18445463208938884355

`3^n*(16*(n+3)-17)`
-/

namespace A393661.P18445463208938884355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ((16 * (n + 3) : ℤ) - 17)

end

end A393661.P18445463208938884355

noncomputable section

/-- A393661: A sequence appearing in the 3-Bratteli diagram, a(n)=3^(n-3)*(16*n-17), n>=3.

Offset 3, canonical program `A393661.P18445463208938884355`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393661 (n : ℕ) : ℤ :=
  A393661.P18445463208938884355.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393661.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393662.P12609403442720714031

`3^n*(16*(n+3)-15)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393662.P12609403442720714031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * ((16 * (n + 3) : ℤ) - 15)

end

end A393662.P12609403442720714031

noncomputable section

/-- A393662: A sequence arising from the 3-Bratteli diagram, a(n) = 3^(n - 3)*(16*n - 15), n>=3.

Offset 3, canonical program `A393662.P12609403442720714031`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(16*(n+3)-15)` (program `A393662.P12609403442720714031`, by `A393662.P12609403442720714031.correct`). Lean does not check the parsing of the name. -/
def A393662 (n : ℕ) : ℤ :=
  A393662.P12609403442720714031.a (n - 3)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3^n*(16*(n+3)-15)` (program `A393662.P12609403442720714031`, by `A393662.P12609403442720714031.correct`). Lean does not check the parsing of the name. -/
def A393662.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393677.P2815755897781841043

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=17`
-/

namespace A393677.P2815755897781841043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 17] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A393677.P2815755897781841043

noncomputable section

/-- A393677: Upper (1,1/2) midsequence of (n^2) and ((n+1)^2); see Comments.

Offset 0, canonical program `A393677.P2815755897781841043`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393677 (n : ℕ) : ℤ :=
  A393677.P2815755897781841043.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393677.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393678.P16894942421807432163

`a(n-1)+a(n-2)-a(n-4)-a(n-5)+a(n-6)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=9, a(4)=16, a(5)=24`
-/

namespace A393678.P16894942421807432163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 9, 16, 24] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 4) - a (n - 5) + a (n - 6)

end

end A393678.P16894942421807432163

noncomputable section

/-- A393678: Lower (1/2,1/3) midsequence of (n^2) and ((n+1)^2); see Comments.

Offset 0, canonical program `A393678.P16894942421807432163`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393678 (n : ℕ) : ℤ :=
  A393678.P16894942421807432163.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393678.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393679.P2971570159515742930

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=10, a(4)=17, a(5)=25, a(6)=35, a(7)=46`
-/

namespace A393679.P2971570159515742930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 5, 10, 17, 25, 35, 46] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + a (n - 8)

end

end A393679.P2971570159515742930

noncomputable section

/-- A393679: Upper (1/2,1/3) midsequence of (n^2) and ((n+1)^2); see Comments.

Offset 0, canonical program `A393679.P2971570159515742930`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393679 (n : ℕ) : ℤ :=
  A393679.P2971570159515742930.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393679.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393680.P17823751236329769493

`a(n-1)+a(n-2)-a(n-4)-a(n-5)+a(n-6)` with `a(0)=1, a(1)=3, a(2)=7, a(3)=12, a(4)=20, a(5)=28`
-/

namespace A393680.P17823751236329769493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 7, 12, 20, 28] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 4) - a (n - 5) + a (n - 6)

end

end A393680.P17823751236329769493

noncomputable section

/-- A393680: Lower (1/2,1/3) midsequence of (n^2) and ((n+2)^2); see Comments.

Offset 0, canonical program `A393680.P17823751236329769493`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393680 (n : ℕ) : ℤ :=
  A393680.P17823751236329769493.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393680.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393681.P11785180152151804745

`ogf((2+2x^2+x^3+2x^4+2x^5+x^7)/(1-2x+x^2-x^6+2x^7-x^8))`
-/

namespace A393681.P11785180152151804745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, 2, 1, 2, 2, 0, 1] [1, -2, 1, 0, 0, 0, -1, 2, -1] n

end

end A393681.P11785180152151804745

noncomputable section

/-- A393681: Upper (1/2,1/3) midsequence of (n^2) and ((n+2)^2); see Comments.

Offset 0, canonical program `A393681.P11785180152151804745`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393681 (n : ℕ) : ℤ :=
  A393681.P11785180152151804745.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393681.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393682.P13212100984617720194

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=7, a(4)=11, a(5)=16, a(6)=22, a(7)=29`
-/

namespace A393682.P13212100984617720194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 7, 11, 16, 22, 29] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + a (n - 8)

end

end A393682.P13212100984617720194

noncomputable section

/-- A393682: Lower (1/3,1/6) midsequence of (n^2) and ((n+2)^2); see Comments.

Offset 0, canonical program `A393682.P13212100984617720194`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393682 (n : ℕ) : ℤ :=
  A393682.P13212100984617720194.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393682.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393683.P8133223760399323745

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8, a(4)=12, a(5)=17, a(6)=23, a(7)=30`
-/

namespace A393683.P8133223760399323745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4, 8, 12, 17, 23, 30] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + a (n - 8)

end

end A393683.P8133223760399323745

noncomputable section

/-- A393683: Upper (1/3,1/6) midsequence of (n^2) and ((n+2)^2); see Comments.

Offset 0, canonical program `A393683.P8133223760399323745`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393683 (n : ℕ) : ℤ :=
  A393683.P8133223760399323745.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393683.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393719.P11444281124353679155

`ogf((1+17x+103x^2+178x^3+103x^4+17x^5+x^6)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A393719.P11444281124353679155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 17, 103, 178, 103, 17, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A393719.P11444281124353679155

noncomputable section

/-- A393719: Sum of next n octahedral numbers (A005900).

Offset 1, canonical program `A393719.P11444281124353679155`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393719 (n : ℕ) : ℤ :=
  A393719.P11444281124353679155.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393719.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393794.P17029044210723335748

`110*(10^(n+2)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393794.P17029044210723335748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  110 * ((10 ^ (n + 2) : ℤ) - 1)

end

end A393794.P17029044210723335748

noncomputable section

/-- A393794: a(n) = 110*(10^(n+1) - 1).

Offset 1, canonical program `A393794.P17029044210723335748`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `110*(10^(n+2)-1)` (program `A393794.P17029044210723335748`, by `A393794.P17029044210723335748.correct`). Lean does not check the parsing of the name. -/
def A393794 (n : ℕ) : ℤ :=
  A393794.P17029044210723335748.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `110*(10^(n+2)-1)` (program `A393794.P17029044210723335748`, by `A393794.P17029044210723335748.correct`). Lean does not check the parsing of the name. -/
def A393794.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393808.P13245784490693188052

`∑{#}[n, gcd((#+1)^4, n+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393808.P13245784490693188052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.gcd ((k + 1) ^ 4) (n + 1)

end

end A393808.P13245784490693188052

noncomputable section

/-- A393808: a(n) = Sum_{k=1..n} gcd(k^4,n).

Offset 1, canonical program `A393808.P13245784490693188052`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^4, n+1)]` (program `A393808.P13245784490693188052`, by `A393808.P13245784490693188052.correct`). Lean does not check the parsing of the name. -/
def A393808 (n : ℕ) : ℤ :=
  (A393808.P13245784490693188052.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^4, n+1)]` (program `A393808.P13245784490693188052`, by `A393808.P13245784490693188052.correct`). Lean does not check the parsing of the name. -/
def A393808.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393855.P18172184643186633945

`ogf((1+21x+23x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A393855.P18172184643186633945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 21, 23, 3] [1, -4, 6, -4, 1] n

end

end A393855.P18172184643186633945

noncomputable section

/-- A393855: Sum of the distinct entries in the central row and central column of the (2*n + 1) X (2*n + 1) square array formed by the integers 1, 2, ..., (2*n + 1)^2 in order.

Offset 0, canonical program `A393855.P18172184643186633945`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393855 (n : ℕ) : ℤ :=
  A393855.P18172184643186633945.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393855.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393901.P5729677441842478698

`(2*(row(n)+1)+col(n)+1-1)*2^(col(n)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393901.P5729677441842478698
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (SequenceMachineLib.triRow n + 1) + (SequenceMachineLib.triCol n + 1) : ℤ) - 1 : ℚ) * (2 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)

end

end A393901.P5729677441842478698

noncomputable section

/-- A393901: Triangle read by rows: T(n,k) = (2*n + k - 1) * 2^(k-2).

Offset 1, canonical program `A393901.P5729677441842478698`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393901 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A393901.P5729677441842478698.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393901.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393907.P16316879088530982332

`ogf((1-12x+38x^2-32x^3)/(1-14x+56x^2-64x^3))`
-/

namespace A393907.P16316879088530982332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -12, 38, -32] [1, -14, 56, -64] n

end

end A393907.P16316879088530982332

noncomputable section

/-- A393907: Number of planar embedding isomorphism classes of the n-Hanoi graph.

Offset 1, canonical program `A393907.P16316879088530982332`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393907 (n : ℕ) : ℤ :=
  A393907.P16316879088530982332.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393907.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393908.P2408239654743318482

`ogf((1-10x+39x^2-78x^3+91x^4-66x^5+30x^6-8x^7+x^8)/(1-13x+63x^2-154x^3+215x^4-189x^5+108x^6-40x^7+9x^8-x^9))`
-/

namespace A393908.P2408239654743318482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10, 39, -78, 91, -66, 30, -8, 1] [1, -13, 63, -154, 215, -189, 108, -40, 9, -1] n

end

end A393908.P2408239654743318482

noncomputable section

/-- A393908: a(n) = Sum_{i=0..n} Sum_{j=0..i} binomial(n+2*i,3*i) * binomial(i+2*j,3*j).

Offset 0, canonical program `A393908.P2408239654743318482`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393908 (n : ℕ) : ℤ :=
  A393908.P2408239654743318482.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393908.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393915.P2780476472627507345

`∑{#}[n, C(n, #)²*C(2*#, #)*#!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393915.P2780476472627507345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k ^ 2 * Nat.choose (2 * k) k * Nat.factorial k

end

end A393915.P2780476472627507345

noncomputable section

/-- A393915: a(n) = Sum_{k=0..n} binomial(n,k)^2 * binomial(2*k,k) * k!.

Offset 0, canonical program `A393915.P2780476472627507345`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)²*C(2*#, #)*#!]` (program `A393915.P2780476472627507345`, by `A393915.P2780476472627507345.correct`). Lean does not check the parsing of the name. -/
def A393915 (n : ℕ) : ℤ :=
  (A393915.P2780476472627507345.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)²*C(2*#, #)*#!]` (program `A393915.P2780476472627507345`, by `A393915.P2780476472627507345.correct`). Lean does not check the parsing of the name. -/
def A393915.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A393945.P3874364795812403129

`ogf((1-2x+2x^2-3x^3)/(1-4x+6x^2-6x^3+4x^4))`
-/

namespace A393945.P3874364795812403129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 2, -3] [1, -4, 6, -6, 4] n

end

end A393945.P3874364795812403129

noncomputable section

/-- A393945: Number of binary words of length n with an even number of occurrences of subword 101.

Offset 0, canonical program `A393945.P3874364795812403129`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393945 (n : ℕ) : ℤ :=
  A393945.P3874364795812403129.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393945.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393957.P14878393042655647116

`ogf((x^3+4x^4-x^5-x^8)/(1-4x^2+6x^4-4x^6+x^8))`
-/

namespace A393957.P14878393042655647116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 4, -1, 0, 0, -1] [1, 0, -4, 0, 6, 0, -4, 0, 1] n

end

end A393957.P14878393042655647116

noncomputable section

/-- A393957: Number of bipartite non-complete simple games with a maximal number of minimal winning pairs.

Offset 1, canonical program `A393957.P14878393042655647116`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393957 (n : ℕ) : ℤ :=
  A393957.P14878393042655647116.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A393957.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A393966.P17334113040274682572

`lt[n, lcm(n, dr(n))]`
-/

namespace A393966.P17334113040274682572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm n (SequenceMachineLib.digitalRoot (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A393966.P17334113040274682572

noncomputable section

/-- A393966: Numbers k which are not divisible by their digital root A010888(k).

Offset 1, canonical program `A393966.P17334113040274682572`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393966 (n : ℕ) : ℤ :=
  (A393966.P17334113040274682572.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A393966.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A393982.P12248329740450704825

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=7, a(2)=49, a(3)=56`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A393982.P12248329740450704825
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 7, 49, 56] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A393982.P12248329740450704825

noncomputable section

/-- A393982: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 7, a(2) = 49, a(3) = 56.

Offset 0, canonical program `A393982.P12248329740450704825`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A393982.P12248329740450704825`, by `A393982.P12248329740450704825.correct`). Lean does not check the parsing of the name. -/
def A393982 (n : ℕ) : ℤ :=
  (A393982.P12248329740450704825.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A393982.P12248329740450704825`, by `A393982.P12248329740450704825.correct`). Lean does not check the parsing of the name. -/
def A393982.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394051.P14398310074069352782

`a(n-a(n-1))+a(n-a(n-2))+(-1)^(n+1)` with `a(0)=1, a(1)=1`
-/

namespace A394051.P14398310074069352782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a ((n : ℤ) - a (n - 1)).toNat + a ((n : ℤ) - a (n - 2)).toNat + (-1) ^ (n + 1)

end

end A394051.P14398310074069352782

noncomputable section

/-- A394051: Hofstadter Q-sequence perturbed by (-1)^n.

Offset 1, canonical program `A394051.P14398310074069352782`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394051 (n : ℕ) : ℤ :=
  A394051.P14398310074069352782.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394051.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394096.P14938851520592758722

`ogf((1-5x+12x^2-18x^3+6x^4+6x^5)/(1-8x+24x^2-34x^3+23x^4-6x^5))`
-/

namespace A394096.P14938851520592758722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 12, -18, 6, 6] [1, -8, 24, -34, 23, -6] n

end

end A394096.P14938851520592758722

noncomputable section

/-- A394096: Number of sets S of nonempty ternary words with n total letters such that no words in S share letters.

Offset 0, canonical program `A394096.P14938851520592758722`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394096 (n : ℕ) : ℤ :=
  A394096.P14938851520592758722.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394096.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394185.P5619514107203186845

`n^3/6+3*n²+41*n/6+3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394185.P5619514107203186845
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℚ) / 6 + (3 * n ^ 2 : ℚ) + (41 * n : ℚ) / 6 + 3

end

end A394185.P5619514107203186845

noncomputable section

/-- A394185: a(n) = n^3/6 + 3*n^2 + 41*n/6 + 3.

Offset 0, canonical program `A394185.P5619514107203186845`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A394185.anchor (n : ℕ) : (A394185 n : ℚ) = (n ^ 3 : ℚ) / 6 + (3 * n ^ 2 : ℚ) + (41 * n : ℚ) / 6 + 3` in `Proof.A394.A394185`. -/
def A394185 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394185.P5619514107203186845.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A394185.anchor (n : ℕ) : (A394185 n : ℚ) = (n ^ 3 : ℚ) / 6 + (3 * n ^ 2 : ℚ) + (41 * n : ℚ) / 6 + 3` in `Proof.A394.A394185`. -/
def A394185.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394192.P9267180659231015820

`n^3-n²+5*n+2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394192.P9267180659231015820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℤ) - (n ^ 2 : ℤ) + (5 * n : ℤ) + 2

end

end A394192.P9267180659231015820

noncomputable section

/-- A394192: a(n) = n^3 - n^2 + 5*n + 2.

Offset 0, canonical program `A394192.P9267180659231015820`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3-n²+5*n+2` (program `A394192.P9267180659231015820`, by `A394192.P9267180659231015820.correct`). Lean does not check the parsing of the name. -/
def A394192 (n : ℕ) : ℤ :=
  A394192.P9267180659231015820.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n^3-n²+5*n+2` (program `A394192.P9267180659231015820`, by `A394192.P9267180659231015820.correct`). Lean does not check the parsing of the name. -/
def A394192.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394222.P9982478139255054001

`(n+1)*gcd(5, n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394222.P9982478139255054001
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.gcd 5 (n + 1)

end

end A394222.P9982478139255054001

noncomputable section

/-- A394222: a(n) = n * gcd(5, n).

Offset 1, canonical program `A394222.P9982478139255054001`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*gcd(5, n+1)` (program `A394222.P9982478139255054001`, by `A394222.P9982478139255054001.correct`). Lean does not check the parsing of the name. -/
def A394222 (n : ℕ) : ℤ :=
  (A394222.P9982478139255054001.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*gcd(5, n+1)` (program `A394222.P9982478139255054001`, by `A394222.P9982478139255054001.correct`). Lean does not check the parsing of the name. -/
def A394222.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394223.P6208972729423307326

`(n+1)*gcd(7, n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394223.P6208972729423307326
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.gcd 7 (n + 1)

end

end A394223.P6208972729423307326

noncomputable section

/-- A394223: a(n) = n * gcd(7, n).

Offset 1, canonical program `A394223.P6208972729423307326`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*gcd(7, n+1)` (program `A394223.P6208972729423307326`, by `A394223.P6208972729423307326.correct`). Lean does not check the parsing of the name. -/
def A394223 (n : ℕ) : ℤ :=
  (A394223.P6208972729423307326.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*gcd(7, n+1)` (program `A394223.P6208972729423307326`, by `A394223.P6208972729423307326.correct`). Lean does not check the parsing of the name. -/
def A394223.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394231.P1695926774520394941

`(5*(2*n-1)*a(n-1)-17*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=5`
-/

namespace A394231.P1695926774520394941
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n a =>
  ((5 * ((2 * n : ℤ) - 1) : ℚ) * a (n - 1) - (17 * ((n : ℤ) - 1) : ℚ) * a (n - 2)) / (n : ℚ)

end

end A394231.P1695926774520394941

noncomputable section

/-- A394231: Expansion of 1 / sqrt(1 - 10*x + 17*x^2).

Offset 0, canonical program `A394231.P1695926774520394941`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394231 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394231.P1695926774520394941.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394231.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394232.P9178413718657827253

`(6*(2*n-1)*a(n-1)-28*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=6`
-/

namespace A394232.P9178413718657827253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 6] fun n a =>
  ((6 * ((2 * n : ℤ) - 1) : ℚ) * a (n - 1) - (28 * ((n : ℤ) - 1) : ℚ) * a (n - 2)) / (n : ℚ)

end

end A394232.P9178413718657827253

noncomputable section

/-- A394232: Expansion of 1 / sqrt(1 - 12*x + 28*x^2).

Offset 0, canonical program `A394232.P9178413718657827253`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394232 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394232.P9178413718657827253.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394232.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394233.P1193346871535408783

`(7*(2*n-1)*a(n-1)-41*(n-1)*a(n-2))/n` with `a(0)=1, a(1)=7`
-/

namespace A394233.P1193346871535408783
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 7] fun n a =>
  ((7 * ((2 * n : ℤ) - 1) : ℚ) * a (n - 1) - (41 * ((n : ℤ) - 1) : ℚ) * a (n - 2)) / (n : ℚ)

end

end A394233.P1193346871535408783

noncomputable section

/-- A394233: Expansion of 1 / sqrt(1 - 14*x + 41*x^2).

Offset 0, canonical program `A394233.P1193346871535408783`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394233 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394233.P1193346871535408783.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394233.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394241.P2425524818343299478

`ogf((3x^2-x^3+7x^4-3x^5+2x^6)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A394241.P2425524818343299478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, -1, 7, -3, 2] [1, -3, 2, 2, -3, 1] n

end

end A394241.P2425524818343299478

noncomputable section

/-- A394241: Minimal value of Sum_{i=1..n-1} p(i)*p(i+1), as p ranges over all permutations of odd numbers {1,3,...,2*n-1}.

Offset 0, canonical program `A394241.P2425524818343299478`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394241 (n : ℕ) : ℤ :=
  A394241.P2425524818343299478.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394241.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394245.P1804355167414229738

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=10, a(2)=100, a(3)=110`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394245.P1804355167414229738
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 10, 100, 110] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A394245.P1804355167414229738

noncomputable section

/-- A394245: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 10, a(2) = 100, a(3) = 110.

Offset 0, canonical program `A394245.P1804355167414229738`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A394245.P1804355167414229738`, by `A394245.P1804355167414229738.correct`). Lean does not check the parsing of the name. -/
def A394245 (n : ℕ) : ℤ :=
  (A394245.P1804355167414229738.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A394245.P1804355167414229738`, by `A394245.P1804355167414229738.correct`). Lean does not check the parsing of the name. -/
def A394245.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394246.P12266151491075365849

`ogf((x+x^3+x^4+2x^5+x^8)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))`
-/

namespace A394246.P12266151491075365849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1, 1, 2, 0, 0, 1] [1, -1, -1, 1, 0, 0, -1, 1, 1, -1] n

end

end A394246.P12266151491075365849

noncomputable section

/-- A394246: Upper (1/3,2/3) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A394246.P12266151491075365849`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394246 (n : ℕ) : ℤ :=
  A394246.P12266151491075365849.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394246.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394270.P250688662164372602

`C(5*n+2, n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394270.P250688662164372602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (5 * n + 2) n

end

end A394270.P250688662164372602

noncomputable section

/-- A394270: a(n) = binomial(5*n+2,n).

Offset 0, canonical program `A394270.P250688662164372602`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(5*n+2, n)` (program `A394270.P250688662164372602`, by `A394270.P250688662164372602.correct`). Lean does not check the parsing of the name. -/
def A394270 (n : ℕ) : ℤ :=
  (A394270.P250688662164372602.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(5*n+2, n)` (program `A394270.P250688662164372602`, by `A394270.P250688662164372602.correct`). Lean does not check the parsing of the name. -/
def A394270.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394272.P4420291000613241711

`ogf((1+13x+144x^2)/(1-31x+244x^2-480x^3))`
-/

namespace A394272.P4420291000613241711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 13, 144] [1, -31, 244, -480] n

end

end A394272.P4420291000613241711

noncomputable section

/-- A394272: Number of induced cubes in the n-Menger sponge graph.

Offset 1, canonical program `A394272.P4420291000613241711`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394272 (n : ℕ) : ℤ :=
  A394272.P4420291000613241711.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394272.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394274.P1363637198758073110

`12*a(n-1)-35*a(n-2)+24*a(n-3)` with `a(0)=1, a(1)=16, a(2)=168`
-/

namespace A394274.P1363637198758073110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16, 168] fun n a =>
  12 * a (n - 1) - 35 * a (n - 2) + 24 * a (n - 3)

end

end A394274.P1363637198758073110

noncomputable section

/-- A394274: Number of induced cubes in the n-Sierpinski carpet graph.

Offset 1, canonical program `A394274.P1363637198758073110`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394274 (n : ℕ) : ℤ :=
  A394274.P1363637198758073110.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394274.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394275.P7956179940845381263

`5*a(n-1)-4*a(n-2)` with `a(0)=10, a(1)=37, a(2)=142`
-/

namespace A394275.P7956179940845381263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [10, 37, 142] fun n a =>
  5 * a (n - 1) - 4 * a (n - 2)

end

end A394275.P7956179940845381263

noncomputable section

/-- A394275: Number of induced cubes in the n-Sierpinski tetrahedron graph.

Offset 1, canonical program `A394275.P7956179940845381263`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394275 (n : ℕ) : ℤ :=
  A394275.P7956179940845381263.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394275.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394276.P14517145404979264635

`ogf((1+6x+14x^2+25x^3+42x^4+26x^5-37x^6-36x^7+25x^8-13x^9-60x^10+7x^11+15x^12-30x^13)/(1-7x^2+21x^4-35x^6+35x^8-21x^10+7x^12-x^14))`
-/

namespace A394276.P14517145404979264635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 14, 25, 42, 26, -37, -36, 25, -13, -60, 7, 15, -30] [1, 0, -7, 0, 21, 0, -35, 0, 35, 0, -21, 0, 7, 0, -1] n

end

end A394276.P14517145404979264635

noncomputable section

/-- A394276: Number of induced cubes in the n-triangular honeycomb queen graph.

Offset 1, canonical program `A394276.P14517145404979264635`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394276 (n : ℕ) : ℤ :=
  A394276.P14517145404979264635.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394276.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394278.P12910530010615437865

`ogf((1+x+8x^4+13x^5-7x^6+4x^7+30x^8+22x^9-20x^10+16x^11+48x^12-6x^13-13x^14+21x^15+24x^16-20x^17+13x^19-7x^20)/(1-3x+3x^2-x^3))`
-/

namespace A394278.P12910530010615437865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 0, 8, 13, -7, 4, 30, 22, -20, 16, 48, -6, -13, 21, 24, -20, 0, 13, -7] [1, -3, 3, -1] n

end

end A394278.P12910530010615437865

noncomputable section

/-- A394278: Number of induced cubes in the n X n fiveleaper graph.

Offset 1, canonical program `A394278.P12910530010615437865`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394278 (n : ℕ) : ℤ :=
  A394278.P12910530010615437865.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394278.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394279.P3204589954781632407

`ogf((1+3x^2)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`
-/

namespace A394279.P3204589954781632407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3] [1, -3, 1, 5, -5, -1, 3, -1] n

end

end A394279.P3204589954781632407

noncomputable section

/-- A394279: Number of induced cubes in the n X n black bishop graph.

Offset 1, canonical program `A394279.P3204589954781632407`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394279 (n : ℕ) : ℤ :=
  A394279.P3204589954781632407.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394279.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394292.P756940595347120147

`ogf((1+x+16x^4-4x^5+4x^6+14x^8+6x^9-7x^10+x^11)/(1-3x+3x^2-x^3))`
-/

namespace A394292.P756940595347120147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 0, 16, -4, 4, 0, 14, 6, -7, 1] [1, -3, 3, -1] n

end

end A394292.P756940595347120147

noncomputable section

/-- A394292: Number of induced cubes in the n X n giraffe graph.

Offset 1, canonical program `A394292.P756940595347120147`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394292 (n : ℕ) : ℤ :=
  A394292.P756940595347120147.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394292.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394293.P13869461825174401717

`ogf((3x+x^3)/(1-3x+x^2+5x^3-5x^4-x^5+3x^6-x^7))`
-/

namespace A394293.P13869461825174401717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 0, 1] [1, -3, 1, 5, -5, -1, 3, -1] n

end

end A394293.P13869461825174401717

noncomputable section

/-- A394293: Number of induced cubes in the n X n white bishop graph.

Offset 1, canonical program `A394293.P13869461825174401717`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394293 (n : ℕ) : ℤ :=
  A394293.P13869461825174401717.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394293.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394307.P9585517144181321218

`ogf((1+x+8x^3+4x^5+10x^6-2x^7+8x^8+x^10+x^11)/(1-3x+3x^2-x^3))`
-/

namespace A394307.P9585517144181321218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 8, 0, 4, 10, -2, 8, 0, 1, 1] [1, -3, 3, -1] n

end

end A394307.P9585517144181321218

noncomputable section

/-- A394307: Number of induced cubes in the n X n zebra graph.

Offset 1, canonical program `A394307.P9585517144181321218`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394307 (n : ℕ) : ℤ :=
  A394307.P9585517144181321218.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394307.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394314.P7002470424039581728

`10*a(n-1)-35*a(n-2)+50*a(n-3)-24*a(n-4)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=12, a(4)=62`
-/

namespace A394314.P7002470424039581728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 12, 62] fun n a =>
  10 * a (n - 1) - 35 * a (n - 2) + 50 * a (n - 3) - 24 * a (n - 4)

end

end A394314.P7002470424039581728

noncomputable section

/-- A394314: a(n) = 2^(2*n-1) - 3^n + 2^n - 1, n > 0; a(0)=0.

Offset 0, canonical program `A394314.P7002470424039581728`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394314 (n : ℕ) : ℤ :=
  A394314.P7002470424039581728.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394314.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394342.P5072940989807657412

`n*(3^n-1)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394342.P5072940989807657412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((3 ^ n : ℤ) - 1) + 1

end

end A394342.P5072940989807657412

noncomputable section

/-- A394342: a(n) = n*(3^n - 1) + 1.

Offset 0, canonical program `A394342.P5072940989807657412`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(3^n-1)+1` (program `A394342.P5072940989807657412`, by `A394342.P5072940989807657412.correct`). Lean does not check the parsing of the name. -/
def A394342 (n : ℕ) : ℤ :=
  A394342.P5072940989807657412.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(3^n-1)+1` (program `A394342.P5072940989807657412`, by `A394342.P5072940989807657412.correct`). Lean does not check the parsing of the name. -/
def A394342.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394372.P2206490494112918782

`a(n-1)+gcd(n+1, a(n-2)*a(n-3))` with `a(0)=1, a(1)=2, a(2)=3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394372.P2206490494112918782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n a =>
  a (n - 1) + Nat.gcd (n + 1) (a (n - 2) * a (n - 3))

end

end A394372.P2206490494112918782

noncomputable section

/-- A394372: a(1)=1, a(2)=2, a(3)=3; for n > 3, a(n) = a(n-1) + gcd(n, a(n-2) * a(n-3)).

Offset 1, canonical program `A394372.P2206490494112918782`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+gcd(n+1, a(n-2)*a(n-3))` (program `A394372.P2206490494112918782`, by `A394372.P2206490494112918782.correct`). Lean does not check the parsing of the name. -/
def A394372 (n : ℕ) : ℤ :=
  (A394372.P2206490494112918782.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+gcd(n+1, a(n-2)*a(n-3))` (program `A394372.P2206490494112918782`, by `A394372.P2206490494112918782.correct`). Lean does not check the parsing of the name. -/
def A394372.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394374.P11444638324699548566

`a(n-1)+(2*(n+1)-1)^(2*(n+1))` with `a(0)=1`
-/

namespace A394374.P11444638324699548566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((2 * (n + 1) : ℤ) - 1) ^ (2 * (n + 1))

end

end A394374.P11444638324699548566

noncomputable section

/-- A394374: a(n) = Sum_{i=1..n} (2*i-1)^(2*i).

Offset 1, canonical program `A394374.P11444638324699548566`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394374 (n : ℕ) : ℤ :=
  A394374.P11444638324699548566.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394374.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394410.P1684294186342874645

`(a(n-1)²+a(n-2)²)/2` with `a(0)=1, a(1)=3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394410.P1684294186342874645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (a (n - 1) ^ 2 + a (n - 2) ^ 2) / 2

end

end A394410.P1684294186342874645

noncomputable section

/-- A394410: Quadratic recurrence sequence with a(1)=1, a(2)=3, and a(n) = (a(n-1)^2 + a(n-2)^2)/2 for n > 2.

Offset 1, canonical program `A394410.P1684294186342874645`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394410 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394410.P1684294186342874645.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394410.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394483.P10327009777441762751

`ogf(1/(1-14x+73x^2-168x^3+144x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394483.P10327009777441762751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -14, 73, -168, 144] n

end

end A394483.P10327009777441762751

noncomputable section

/-- A394483: Expansion of 1/((1-3*x)^2*(1-4*x)^2).

Offset 0, canonical program `A394483.P10327009777441762751`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+73x^2-168x^3+144x^4))` (program `A394483.P10327009777441762751`, by `A394483.P10327009777441762751.correct`). Lean does not check the parsing of the name. -/
def A394483 (n : ℕ) : ℤ :=
  A394483.P10327009777441762751.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+73x^2-168x^3+144x^4))` (program `A394483.P10327009777441762751`, by `A394483.P10327009777441762751.correct`). Lean does not check the parsing of the name. -/
def A394483.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394499.P7830385450786944049

`∑[∑[8-a(n-1)]]` with `a(0)=0, a(1)=4, a(2)=1, a(3)=6`
-/

namespace A394499.P7830385450786944049
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 1, 6] fun n f2 =>
  8 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A394499.P7830385450786944049

noncomputable section

/-- A394499: Starting at one corner of n X n grid of dots, the maximum number of edges that can be drawn without lifting the pencil or going over a previously drawn edge.

Offset 1, canonical program `A394499.P7830385450786944049`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A394499 (n : ℕ) : ℤ :=
  A394499.P7830385450786944049.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A394499.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A394526.P7639771569929179932

`n*(5^n-1)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394526.P7639771569929179932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((5 ^ n : ℤ) - 1) + 1

end

end A394526.P7639771569929179932

noncomputable section

/-- A394526: a(n) = n*(5^n - 1) + 1.

Offset 0, canonical program `A394526.P7639771569929179932`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(5^n-1)+1` (program `A394526.P7639771569929179932`, by `A394526.P7639771569929179932.correct`). Lean does not check the parsing of the name. -/
def A394526 (n : ℕ) : ℤ :=
  A394526.P7639771569929179932.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(5^n-1)+1` (program `A394526.P7639771569929179932`, by `A394526.P7639771569929179932.correct`). Lean does not check the parsing of the name. -/
def A394526.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394565.P11846621640199777546

`C(5*n+3, n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394565.P11846621640199777546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (5 * n + 3) n

end

end A394565.P11846621640199777546

noncomputable section

/-- A394565: a(n) = binomial(5*n+3,n).

Offset 0, canonical program `A394565.P11846621640199777546`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(5*n+3, n)` (program `A394565.P11846621640199777546`, by `A394565.P11846621640199777546.correct`). Lean does not check the parsing of the name. -/
def A394565 (n : ℕ) : ℤ :=
  (A394565.P11846621640199777546.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(5*n+3, n)` (program `A394565.P11846621640199777546`, by `A394565.P11846621640199777546.correct`). Lean does not check the parsing of the name. -/
def A394565.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394572.P3430094835660377810

`ceil(2^(n-4)*(10*n-3-(-1)^n))`
-/

namespace A394572.P3430094835660377810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 4 : ℤ) * ((10 * n : ℤ) - 3 - (-1) ^ n : ℚ)⌉

end

end A394572.P3430094835660377810

noncomputable section

/-- A394572: Minimal value of Sum_{i=1..n} p(i)*p((i mod n)+1), as p ranges over all permutations of powers of 2 {1,2,4,...,2^(n-1)}.

Offset 0, canonical program `A394572.P3430094835660377810`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394572 (n : ℕ) : ℤ :=
  A394572.P3430094835660377810.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394572.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394582.P68130475209840128

`(row(n)-col(n)+1)*T(n-1,k-1)+(col(n)+1)%2*T(n-1,k)` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394582.P68130475209840128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * SequenceMachineLib.triUpLeft a n + (((SequenceMachineLib.triCol n + 1) % 2 : ℕ) : ℤ) * SequenceMachineLib.triUp a n

end

end A394582.P68130475209840128

noncomputable section

/-- A394582: Square array read by ascending antidiagonals: T(n, k) = n * T(n, k-1) + (k mod 2) * T(n-1, k), and T(n, 1) = T(1, k) = 1.

Offset 1, canonical program `A394582.P68130475209840128`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-col(n)+1)*T(n-1,k-1)+(col(n)+1)%2*T(n-1,k)` (program `A394582.P68130475209840128`, by `A394582.P68130475209840128.correct`). Lean does not check the parsing of the name. -/
def A394582 (n : ℕ) : ℤ :=
  A394582.P68130475209840128.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-col(n)+1)*T(n-1,k-1)+(col(n)+1)%2*T(n-1,k)` (program `A394582.P68130475209840128`, by `A394582.P68130475209840128.correct`). Lean does not check the parsing of the name. -/
def A394582.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394613.P2998779106927904544

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=4, a(2)=16, a(3)=20`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394613.P2998779106927904544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 16, 20] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A394613.P2998779106927904544

noncomputable section

/-- A394613: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 4, a(2) = 16, a(3) = 20.

Offset 0, canonical program `A394613.P2998779106927904544`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A394613.P2998779106927904544`, by `A394613.P2998779106927904544.correct`). Lean does not check the parsing of the name. -/
def A394613 (n : ℕ) : ℤ :=
  (A394613.P2998779106927904544.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A394613.P2998779106927904544`, by `A394613.P2998779106927904544.correct`). Lean does not check the parsing of the name. -/
def A394613.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394642.P11416306177130536638

`C(7*n, 2*n)*C(5*n, 2*n)*C(3*n, n)`
-/

namespace A394642.P11416306177130536638
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (7 * n) (2 * n) * Nat.choose (5 * n) (2 * n) * Nat.choose (3 * n) n

end

end A394642.P11416306177130536638

noncomputable section

/-- A394642: a(n) = (7*n)!/(n!*((2*n)!)^3).

Offset 0, canonical program `A394642.P11416306177130536638`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394642 (n : ℕ) : ℤ :=
  (A394642.P11416306177130536638.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394642.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394644.P4630803448087939545

`a(n-1)+4*(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A394644.P4630803448087939545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) + 4 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * a (n - 3)

end

end A394644.P4630803448087939545

noncomputable section

/-- A394644: Expansion of e.g.f. exp((4/3)*x^3+x).

Offset 0, canonical program `A394644.P4630803448087939545`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394644 (n : ℕ) : ℤ :=
  A394644.P4630803448087939545.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394644.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394656.P12460803549318427871

`C(n, 3)+4*C(n, 4)+10*C(n, 5)+20*C(n, 6)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394656.P12460803549318427871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 3 + 4 * Nat.choose n 4 + 10 * Nat.choose n 5 + 20 * Nat.choose n 6

end

end A394656.P12460803549318427871

noncomputable section

/-- A394656: a(n) = binomial(n,3) + 4*binomial(n,4) + 10*binomial(n,5) + 20*binomial(n,6).

Offset 0, canonical program `A394656.P12460803549318427871`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, 3)+4*C(n, 4)+10*C(n, 5)+20*C(n, 6)` (program `A394656.P12460803549318427871`, by `A394656.P12460803549318427871.correct`). Lean does not check the parsing of the name. -/
def A394656 (n : ℕ) : ℤ :=
  (A394656.P12460803549318427871.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, 3)+4*C(n, 4)+10*C(n, 5)+20*C(n, 6)` (program `A394656.P12460803549318427871`, by `A394656.P12460803549318427871.correct`). Lean does not check the parsing of the name. -/
def A394656.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394666.P6183646248450568136

`(n+1)!%(2*(n+1)-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394666.P6183646248450568136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Nat.factorial (n + 1) : ℤ) ((2 * (n + 1) : ℤ) - 1)

end

end A394666.P6183646248450568136

noncomputable section

/-- A394666: a(n) = n! mod (2*n - 1).

Offset 1, canonical program `A394666.P6183646248450568136`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)!%(2*(n+1)-1)` (program `A394666.P6183646248450568136`, by `A394666.P6183646248450568136.correct`). Lean does not check the parsing of the name. -/
def A394666 (n : ℕ) : ℤ :=
  A394666.P6183646248450568136.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)!%(2*(n+1)-1)` (program `A394666.P6183646248450568136`, by `A394666.P6183646248450568136.correct`). Lean does not check the parsing of the name. -/
def A394666.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394678.P14362963184433160294

`((n+1)!-1)%(n+1)²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394678.P14362963184433160294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.factorial (n + 1) : ℤ) - 1) ((n + 1) ^ 2 : ℤ)

end

end A394678.P14362963184433160294

noncomputable section

/-- A394678: a(n) = (n! - 1) mod n^2.

Offset 1, canonical program `A394678.P14362963184433160294`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)!-1)%(n+1)²` (program `A394678.P14362963184433160294`, by `A394678.P14362963184433160294.correct`). Lean does not check the parsing of the name. -/
def A394678 (n : ℕ) : ℤ :=
  A394678.P14362963184433160294.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+1)!-1)%(n+1)²` (program `A394678.P14362963184433160294`, by `A394678.P14362963184433160294.correct`). Lean does not check the parsing of the name. -/
def A394678.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394681.P1617660832264607447

`n²*a(n-1)+n!` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394681.P1617660832264607447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n ^ 2 * a (n - 1) + Nat.factorial n

end

end A394681.P1617660832264607447

noncomputable section

/-- A394681: a(0) = 1 and a(n) = n^2*a(n-1) + n! for n > 0.

Offset 0, canonical program `A394681.P1617660832264607447`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*a(n-1)+n!` (program `A394681.P1617660832264607447`, by `A394681.P1617660832264607447.correct`). Lean does not check the parsing of the name. -/
def A394681 (n : ℕ) : ℤ :=
  (A394681.P1617660832264607447.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*a(n-1)+n!` (program `A394681.P1617660832264607447`, by `A394681.P1617660832264607447.correct`). Lean does not check the parsing of the name. -/
def A394681.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394687.P13527997651660792343

`∑{#}[floor(n/2)-1, floor(sqrt((#+1)²+n+1))-(#+1)]`
-/

namespace A394687.P13527997651660792343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((Nat.sqrt ((k + 1) ^ 2 + (n + 1)) : ℤ) - (k + 1 : ℤ))

end

end A394687.P13527997651660792343

noncomputable section

/-- A394687: Number of ordered pairs of positive integers (a,b) with a < b such that b^2 - a^2 <= n.

Offset 1, canonical program `A394687.P13527997651660792343`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394687 (n : ℕ) : ℤ :=
  A394687.P13527997651660792343.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394687.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394707.P10635381308533172003

`∑{#}[floor(n/2), C(n, #)*C(2*n, n-2*#)]`
-/

namespace A394707.P10635381308533172003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k * Nat.choose (2 * n) ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A394707.P10635381308533172003

noncomputable section

/-- A394707: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x^2) )^n.

Offset 0, canonical program `A394707.P10635381308533172003`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394707 (n : ℕ) : ℤ :=
  (A394707.P10635381308533172003.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394707.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394709.P12601448949882021901

`∑{#}[n, C(n, #)*C(3*n, n+2*#)]`
-/

namespace A394709.P12601448949882021901
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (3 * n) (n + 2 * k)

end

end A394709.P12601448949882021901

noncomputable section

/-- A394709: Coefficient of x^(2*n) in the expansion of ( (1+x)^3 * (1+x^2) )^n.

Offset 0, canonical program `A394709.P12601448949882021901`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394709 (n : ℕ) : ℤ :=
  (A394709.P12601448949882021901.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394709.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394716.P80698359387520326

`(n^3+(n-1)^3)*a(n-1)-(n-1)^6*a(n-2)+(n-2)!^3` with `a(0)=0, a(1)=0`
-/

namespace A394716.P80698359387520326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  ((n ^ 3 : ℤ) + ((n : ℤ) - 1) ^ 3) * a (n - 1) - ((n : ℤ) - 1) ^ 6 * a (n - 2) + (Nat.factorial ((n : ℤ) - 2).toNat ^ 3 : ℤ)

end

end A394716.P80698359387520326

noncomputable section

/-- A394716: a(n) = Sum_{1 <= i < j <= n} ( n!/(i*j) )^3.

Offset 0, canonical program `A394716.P80698359387520326`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394716 (n : ℕ) : ℤ :=
  A394716.P80698359387520326.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394716.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394722.P11834188705598649894

`ogf((1-7x+31x^2-4x^3+233x^4+307x^5+435x^6+512x^7+172x^8)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`
-/

namespace A394722.P11834188705598649894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, 31, -4, 233, 307, 435, 512, 172] [1, -9, 36, -84, 126, -126, 84, -36, 9, -1] n

end

end A394722.P11834188705598649894

noncomputable section

/-- A394722: Number of transitive relations on an n-set with at most four ordered pairs.

Offset 0, canonical program `A394722.P11834188705598649894`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394722 (n : ℕ) : ℤ :=
  A394722.P11834188705598649894.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394722.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394724.P2376370618956943717

`C(7*n, n)*C(6*n, n)*C(5*n, n)`
-/

namespace A394724.P2376370618956943717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (7 * n) n * Nat.choose (6 * n) n * Nat.choose (5 * n) n

end

end A394724.P2376370618956943717

noncomputable section

/-- A394724: a(n) = (7*n)!/((4*n)!*(n!)^3).

Offset 0, canonical program `A394724.P2376370618956943717`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394724 (n : ℕ) : ℤ :=
  (A394724.P2376370618956943717.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394724.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394783.P15713723112550969364

`(row(n)+1)^col(n)*col(n)!`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394783.P15713723112550969364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1) ^ SequenceMachineLib.triCol n * Nat.factorial (SequenceMachineLib.triCol n)

end

end A394783.P15713723112550969364

noncomputable section

/-- A394783: Triangle read by rows: T(n,k) = n^(k-1)*(k - 1)! with 1 <= k <= n.

Offset 1, canonical program `A394783.P15713723112550969364`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)^col(n)*col(n)!` (program `A394783.P15713723112550969364`, by `A394783.P15713723112550969364.correct`). Lean does not check the parsing of the name. -/
def A394783 (n : ℕ) : ℤ :=
  (A394783.P15713723112550969364.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)^col(n)*col(n)!` (program `A394783.P15713723112550969364`, by `A394783.P15713723112550969364.correct`). Lean does not check the parsing of the name. -/
def A394783.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394799.P17718767721472478372

`a(n-1)+(n-2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394799.P17718767721472478372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) + ((n : ℤ) - 2) * a (n - 3)

end

end A394799.P17718767721472478372

noncomputable section

/-- A394799: a(0) = a(1) = a(2) = 1; a(n) = a(n-1) + (n-2)*a(n-3).

Offset 0, canonical program `A394799.P17718767721472478372`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+(n-2)*a(n-3)` (program `A394799.P17718767721472478372`, by `A394799.P17718767721472478372.correct`). Lean does not check the parsing of the name. -/
def A394799 (n : ℕ) : ℤ :=
  A394799.P17718767721472478372.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+(n-2)*a(n-3)` (program `A394799.P17718767721472478372`, by `A394799.P17718767721472478372.correct`). Lean does not check the parsing of the name. -/
def A394799.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394800.P14186958594767963629

`a(n-1)+(n-3)*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394800.P14186958594767963629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1] fun n a =>
  a (n - 1) + ((n : ℤ) - 3) * a (n - 4)

end

end A394800.P14186958594767963629

noncomputable section

/-- A394800: a(0) = a(1) = a(2) = a(3) = 1; a(n) = a(n-1) + (n-3)*a(n-4).

Offset 0, canonical program `A394800.P14186958594767963629`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+(n-3)*a(n-4)` (program `A394800.P14186958594767963629`, by `A394800.P14186958594767963629.correct`). Lean does not check the parsing of the name. -/
def A394800 (n : ℕ) : ℤ :=
  A394800.P14186958594767963629.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+(n-3)*a(n-4)` (program `A394800.P14186958594767963629`, by `A394800.P14186958594767963629.correct`). Lean does not check the parsing of the name. -/
def A394800.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394826.P7131145599016417989

`ogf((1+2x+2x^2-x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A394826.P7131145599016417989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, -1] [1, -4, 6, -4, 1] n

end

end A394826.P7131145599016417989

noncomputable section

/-- A394826: The tetrahemihexahedral numbers.

Offset 1, canonical program `A394826.P7131145599016417989`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394826 (n : ℕ) : ℤ :=
  A394826.P7131145599016417989.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394826.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394829.P11026715478194024039

`ogf((8x+2x^2+8x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A394829.P11026715478194024039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, 2, 8] [1, -1, -2, 2, 1, -1] n

end

end A394829.P11026715478194024039

noncomputable section

/-- A394829: Numbers of the form h*(9*h+1), where h = 0, -1, 1, -2, 2, -3, 3, ...

Offset 0, canonical program `A394829.P11026715478194024039`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394829 (n : ℕ) : ℤ :=
  A394829.P11026715478194024039.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394829.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394853.P14258243174522133884

`∑{#}[n, 5^#*C(#+2, 2)*C(6*n+6, n-#)]`
-/

namespace A394853.P14258243174522133884
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 5 ^ k * Nat.choose (k + 2) 2 * Nat.choose (6 * n + 6) ((n : ℤ) - (k : ℤ)).toNat

end

end A394853.P14258243174522133884

noncomputable section

/-- A394853: Expansion of g^7/(6-5*g)^4, where g = 1+x*g^6 is the g.f. of A002295.

Offset 0, canonical program `A394853.P14258243174522133884`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394853 (n : ℕ) : ℤ :=
  (A394853.P14258243174522133884.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394853.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394872.P4178281104492012316

`C(row(n), col(n))*C(2*row(n)+2, col(n))*2^col(n)/(col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394872.P4178281104492012316
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) * Nat.choose (2 * SequenceMachineLib.triRow n + 2) (SequenceMachineLib.triCol n) * 2 ^ SequenceMachineLib.triCol n : ℚ) / (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A394872.P4178281104492012316

noncomputable section

/-- A394872: Triangle read by rows: T(n, k) = binomial(n, k) * binomial(2*n + 2, k) * 2^k / (k + 1).

Offset 0, canonical program `A394872.P4178281104492012316`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394872 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394872.P4178281104492012316.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394872.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394882.P13165600796623905956

`3*a(n-1)+(n+1)%2*floor(2^(n+2)/3)` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394882.P13165600796623905956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (((n + 1) % 2 : ℕ) : ℤ) * ⌊(2 ^ (n + 2) : ℚ) / 3⌋

end

end A394882.P13165600796623905956

noncomputable section

/-- A394882: a(n) = 3*a(n-1) + (n mod 2)*floor(2^(n+1)/3) for n > 1, a(1) = 1.

Offset 1, canonical program `A394882.P13165600796623905956`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+(n+1)%2*floor(2^(n+2)/3)` (program `A394882.P13165600796623905956`, by `A394882.P13165600796623905956.correct`). Lean does not check the parsing of the name. -/
def A394882 (n : ℕ) : ℤ :=
  A394882.P13165600796623905956.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)+(n+1)%2*floor(2^(n+2)/3)` (program `A394882.P13165600796623905956`, by `A394882.P13165600796623905956.correct`). Lean does not check the parsing of the name. -/
def A394882.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394883.P10124739734711994868

`(n+1)²*(n+2)*(n+3)*(2*(n+1)+1)*(2*(n+1)+3)*(5*(n+1)-1)/360`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394883.P10124739734711994868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 * (n + 2) * (n + 3) * (2 * (n + 1) + 1) * (2 * (n + 1) + 3) : ℤ) * ((5 * (n + 1) : ℤ) - 1) : ℚ) / 360

end

end A394883.P10124739734711994868

noncomputable section

/-- A394883: a(n) = n^2*(n + 1)*(n + 2)*(2*n + 1)*(2*n + 3)*(5*n - 1)/360.

Offset 1, canonical program `A394883.P10124739734711994868`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A394883.anchor (n : ℕ) : (A394883 (n + 1) : ℚ) = (((n + 1) ^ 2 * (n + 2) * (n + 3) * (2 * (n + 1) + 1) * (2 * (n + 1) + 3) : ℤ) * ((5 * (n + 1) : ℤ) - 1) : ℚ) / 360` in `Proof.A394.A394883`. -/
def A394883 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394883.P10124739734711994868.a (n - 1))

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A394883.anchor (n : ℕ) : (A394883 (n + 1) : ℚ) = (((n + 1) ^ 2 * (n + 2) * (n + 3) * (2 * (n + 1) + 1) * (2 * (n + 1) + 3) : ℤ) * ((5 * (n + 1) : ℤ) - 1) : ℚ) / 360` in `Proof.A394.A394883`. -/
def A394883.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394903.P272038596754920444

`20*a(n-1)-123*a(n-2)+216*a(n-3)` with `a(0)=0, a(1)=0, a(2)=12`
-/

namespace A394903.P272038596754920444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 12] fun n a =>
  20 * a (n - 1) - 123 * a (n - 2) + 216 * a (n - 3)

end

end A394903.P272038596754920444

noncomputable section

/-- A394903: Number of square grid edges that are visible through the n-th order Sierpinski carpet fractal.

Offset 0, canonical program `A394903.P272038596754920444`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394903 (n : ℕ) : ℤ :=
  A394903.P272038596754920444.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394903.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394910.P3264450806562427826

`ogf((1-7x-103x^2+234x^3)/(1-20x+36x^2))`
-/

namespace A394910.P3264450806562427826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -7, -103, 234] [1, -20, 36] n

end

end A394910.P3264450806562427826

noncomputable section

/-- A394910: a(n) = numerator( (2/3)^n*(1/8 - (1/24)*(1/9)^n) ).

Offset 0, canonical program `A394910.P3264450806562427826`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394910 (n : ℕ) : ℤ :=
  A394910.P3264450806562427826.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394910.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394916.P7595939199395741070

`∑{#}[n, (#+1)*5^#*C(5*n-#, n-#)]`
-/

namespace A394916.P7595939199395741070
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * 5 ^ k * Nat.choose ((5 * n : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (k : ℤ)).toNat

end

end A394916.P7595939199395741070

noncomputable section

/-- A394916: Expansion of (Sum_{k>=0} binomial(5*k,k) * x^k)^3.

Offset 0, canonical program `A394916.P7595939199395741070`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394916 (n : ℕ) : ℤ :=
  (A394916.P7595939199395741070.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A394916.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A394938.P12412694586539431707

`floor(log2(2*(n+2)-1))+floor(log2(2*(n+2)-1-2^(floor(log2(2*(n+2)-2))-1)))+2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394938.P12412694586539431707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.log 2 ((2 * (n + 2) : ℤ) - 1).toNat : ℤ) + ⌊Real.logb 2 (((2 * (n + 2) : ℤ) - 1 : ℚ) - (2 : ℚ) ^ ((Nat.log 2 ((2 * (n + 2) : ℤ) - 2).toNat : ℤ) - 1 : ℤ) : ℝ)⌋ + 2

end

end A394938.P12412694586539431707

noncomputable section

/-- A394938: a(n) = floor(log_2(2*n - 1)) + floor(log_2(2*n - 1 - 2^(floor(log_2(2*n - 2)) - 1))) + 2.

Offset 2, canonical program `A394938.P12412694586539431707`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(log2(2*(n+2)-1))+floor(log2(2*(n+2)-1-2^(floor(log2(2*(n+2)-2))-1)))+2` (program `A394938.P12412694586539431707`, by `A394938.P12412694586539431707.correct`). Lean does not check the parsing of the name. -/
def A394938 (n : ℕ) : ℤ :=
  A394938.P12412694586539431707.a (n - 2)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(log2(2*(n+2)-1))+floor(log2(2*(n+2)-1-2^(floor(log2(2*(n+2)-2))-1)))+2` (program `A394938.P12412694586539431707`, by `A394938.P12412694586539431707.correct`). Lean does not check the parsing of the name. -/
def A394938.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A394960.P6409184033975738542

`(2^(n-1)-1)*(2^n-3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A394960.P6409184033975738542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) * ((2 ^ n : ℤ) - 3 : ℚ)

end

end A394960.P6409184033975738542

noncomputable section

/-- A394960: a(n) = (2^(n-1)-1) * (2^n-3).

Offset 0, canonical program `A394960.P6409184033975738542`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A394960.anchor (n : ℕ) : (A394960 n : ℚ) = ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) * ((2 ^ n : ℤ) - 3 : ℚ)` in `Proof.A394.A394960`. -/
def A394960 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A394960.P6409184033975738542.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A394960.anchor (n : ℕ) : (A394960 n : ℚ) = ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - 1) * ((2 ^ n : ℤ) - 3 : ℚ)` in `Proof.A394.A394960`. -/
def A394960.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395025.P3756625425658122689

`(n-1)*((n-2)*a(n-3)-2*a(n-2))+(n+1)*a(n-1)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A395025.P3756625425658122689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  ((n : ℤ) - 1) * (((n : ℤ) - 2) * a (n - 3) - 2 * a (n - 2)) + (n + 1 : ℤ) * a (n - 1)

end

end A395025.P3756625425658122689

noncomputable section

/-- A395025: a(n) = n! * [x^n] exp(x-x^2/2)/(1 - x).

Offset 0, canonical program `A395025.P3756625425658122689`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395025 (n : ℕ) : ℤ :=
  A395025.P3756625425658122689.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395025.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395029.P17845111885337283828

`3*a(n-1)+a(n-2)-2*a(n-4)` with `a(0)=6, a(1)=22, a(2)=68, a(3)=222`
-/

namespace A395029.P17845111885337283828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 22, 68, 222] fun n a =>
  3 * a (n - 1) + a (n - 2) - 2 * a (n - 4)

end

end A395029.P17845111885337283828

noncomputable section

/-- A395029: Number of {0,1}-labelings of the ladder graph L_n that are unchanged when every vertex updates to the majority of itself and its neighbors, keeping its value on a tie.

Offset 2, canonical program `A395029.P17845111885337283828`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395029 (n : ℕ) : ℤ :=
  A395029.P17845111885337283828.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395029.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395031.P6141989788099420546

`14*n^3+28*n²+12*n+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395031.P6141989788099420546
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  14 * n ^ 3 + 28 * n ^ 2 + 12 * n + 1

end

end A395031.P6141989788099420546

noncomputable section

/-- A395031: a(n) = 14*n^3 + 28*n^2 + 12*n + 1.

Offset 0, canonical program `A395031.P6141989788099420546`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `14*n^3+28*n²+12*n+1` (program `A395031.P6141989788099420546`, by `A395031.P6141989788099420546.correct`). Lean does not check the parsing of the name. -/
def A395031 (n : ℕ) : ℤ :=
  (A395031.P6141989788099420546.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `14*n^3+28*n²+12*n+1` (program `A395031.P6141989788099420546`, by `A395031.P6141989788099420546.correct`). Lean does not check the parsing of the name. -/
def A395031.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395066.P3395766505635702142

`T(n-1,k)+row(n)^4*T(n-1,k-1)` with `a(0)=1`
-/

namespace A395066.P3395766505635702142
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n ^ 4 * SequenceMachineLib.triUpLeft a n

end

end A395066.P3395766505635702142

noncomputable section

/-- A395066: Triangle T(n,k), n >= 0, 0 <= k <= n, read by rows, where T(n,k) = [x^k] Product_{j=0..n} (1 + j^4*x).

Offset 0, canonical program `A395066.P3395766505635702142`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395066 (n : ℕ) : ℤ :=
  (A395066.P3395766505635702142.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395066.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395068.P11899098471299221882

`(n^4+(n-1)^4)*a(n-1)-(n-1)^8*a(n-2)+(n-2)!^4` with `a(0)=0, a(1)=0`
-/

namespace A395068.P11899098471299221882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  ((n ^ 4 : ℤ) + ((n : ℤ) - 1) ^ 4) * a (n - 1) - ((n : ℤ) - 1) ^ 8 * a (n - 2) + (Nat.factorial ((n : ℤ) - 2).toNat ^ 4 : ℤ)

end

end A395068.P11899098471299221882

noncomputable section

/-- A395068: a(n) = Sum_{1 <= i < j <= n} ( n!/(i*j) )^4.

Offset 0, canonical program `A395068.P11899098471299221882`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395068 (n : ℕ) : ℤ :=
  A395068.P11899098471299221882.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395068.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395078.P9459863737539253753

`∑{#}[n, C(n, #)*#^(n+#)*(1-#)^(n-#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395078.P9459863737539253753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * k ^ (n + k) : ℚ) * (1 - (k : ℤ) : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A395078.P9459863737539253753

noncomputable section

/-- A395078: a(n) = Sum_{j=0..n} binomial(n, j) * j^(n + j) * (1 - j)^(n - j).

Offset 0, canonical program `A395078.P9459863737539253753`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A395078.anchor (n : ℕ) : (A395078 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k * k ^ (n + k) : ℚ) * (1 - (k : ℤ) : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)` in `Proof.A395.A395078`. -/
def A395078 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395078.P9459863737539253753.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A395078.anchor (n : ℕ) : (A395078 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k * k ^ (n + k) : ℚ) * (1 - (k : ℤ) : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)` in `Proof.A395.A395078`. -/
def A395078.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395079.P3032032692644192815

`∑{#}[n, n^#*C(n+1, #+1)*C(2*n+2, #)/(n+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395079.P3032032692644192815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n ^ k * Nat.choose (n + 1) (k + 1) * Nat.choose (2 * n + 2) k : ℚ) / (n + 1 : ℚ)

end

end A395079.P3032032692644192815

noncomputable section

/-- A395079: a(n) = Sum_{k=0..n} n^k * binomial(n + 1, k + 1) * binomial(2*n + 2, k) / (n + 1).

Offset 0, canonical program `A395079.P3032032692644192815`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395079 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395079.P3032032692644192815.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395079.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395108.P12396600524207027521

`ogf((1-2x^2+2x^3)/(1-3x+6x^3-4x^4))`
-/

namespace A395108.P12396600524207027521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 2] [1, -3, 0, 6, -4] n

end

end A395108.P12396600524207027521

noncomputable section

/-- A395108: Number of points covered by a minimal level n H-Tree on a square lattice.

Offset 0, canonical program `A395108.P12396600524207027521`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395108 (n : ℕ) : ℤ :=
  A395108.P12396600524207027521.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395108.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395109.P17246433840384259036

`ogf((1+2x-2x^2+2x^3)/(1-x-6x^2+6x^3+8x^4-8x^5))`
-/

namespace A395109.P17246433840384259036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2, 2] [1, -1, -6, 6, 8, -8] n

end

end A395109.P17246433840384259036

noncomputable section

/-- A395109: Number of points covered by a regular level n H-Tree on a square lattice.

Offset 0, canonical program `A395109.P17246433840384259036`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395109 (n : ℕ) : ℤ :=
  A395109.P17246433840384259036.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395109.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395184.P8852498894924238411

`3*a(n-1)+8*a(n-2)-8*a(n-3)` with `a(0)=1, a(1)=3, a(2)=9`
-/

namespace A395184.P8852498894924238411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9] fun n a =>
  3 * a (n - 1) + 8 * a (n - 2) - 8 * a (n - 3)

end

end A395184.P8852498894924238411

noncomputable section

/-- A395184: Totals of the base-3 run-length transform of the Jacobsthal numbers.

Offset 0, canonical program `A395184.P8852498894924238411`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395184 (n : ℕ) : ℤ :=
  A395184.P8852498894924238411.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395184.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395241.P8661816280605708552

`n²*(4*n+3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395241.P8661816280605708552
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 * (4 * n + 3)

end

end A395241.P8661816280605708552

noncomputable section

/-- A395241: a(n) = n^2*(4*n + 3).

Offset 0, canonical program `A395241.P8661816280605708552`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(4*n+3)` (program `A395241.P8661816280605708552`, by `A395241.P8661816280605708552.correct`). Lean does not check the parsing of the name. -/
def A395241 (n : ℕ) : ℤ :=
  (A395241.P8661816280605708552.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n²*(4*n+3)` (program `A395241.P8661816280605708552`, by `A395241.P8661816280605708552.correct`). Lean does not check the parsing of the name. -/
def A395241.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395242.P15390615474782616163

`comp[or(n, 2*and(2*n, n))]`
-/

namespace A395242.P15390615474782616163
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 * Nat.land (2 * n) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A395242.P15390615474782616163

noncomputable section

/-- A395242: Numbers whose binary representation contains isolated digits "11" at least once.

Offset 1, canonical program `A395242.P15390615474782616163`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A395242 (n : ℕ) : ℤ :=
  (A395242.P15390615474782616163.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A395242.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A395245.P3705972980554811711

`(n-2)*a(n-1)+(n-1)!*floor(n²/4)` with `a(0)=0`
-/

namespace A395245.P3705972980554811711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ((n : ℤ) - 2) * a (n - 1) + (Nat.factorial ((n : ℤ) - 1).toNat : ℤ) * ⌊(n ^ 2 : ℚ) / 4⌋

end

end A395245.P3705972980554811711

noncomputable section

/-- A395245: Sum over all permutations of [n] of the number of doubly shaded squares in a certain graphical representation of the permutations.

Offset 0, canonical program `A395245.P3705972980554811711`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395245 (n : ℕ) : ℤ :=
  A395245.P3705972980554811711.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395245.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395260.P1935786938111893379

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=4, a(1)=13, a(2)=33, a(3)=71, a(4)=136`
-/

namespace A395260.P1935786938111893379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 13, 33, 71, 136] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A395260.P1935786938111893379

noncomputable section

/-- A395260: Number of order-convex subsets of the rectangular grid poset [2] X [n] with componentwise partial order.

Offset 1, canonical program `A395260.P1935786938111893379`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395260 (n : ℕ) : ℤ :=
  A395260.P1935786938111893379.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395260.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395266.P17042320103219594228

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=5, a(2)=25, a(3)=30`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395266.P17042320103219594228
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 25, 30] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A395266.P17042320103219594228

noncomputable section

/-- A395266: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 5, a(2) = 25, a(3) = 30.

Offset 0, canonical program `A395266.P17042320103219594228`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395266.P17042320103219594228`, by `A395266.P17042320103219594228.correct`). Lean does not check the parsing of the name. -/
def A395266 (n : ℕ) : ℤ :=
  (A395266.P17042320103219594228.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395266.P17042320103219594228`, by `A395266.P17042320103219594228.correct`). Lean does not check the parsing of the name. -/
def A395266.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395328.P11782026124961658442

`1+ceil(log2(n+2))+ceil(log2(n+3))`
-/

namespace A395328.P11782026124961658442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌈Real.logb 2 (n + 2 : ℝ)⌉ + ⌈Real.logb 2 (n + 3 : ℝ)⌉

end

end A395328.P11782026124961658442

noncomputable section

/-- A395328: Bipartite dimension of the n-barbell graph.

Offset 3, canonical program `A395328.P11782026124961658442`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395328 (n : ℕ) : ℤ :=
  A395328.P11782026124961658442.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395328.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395339.P5668913182773683691

`ogf((1+4x+11x^2)/(1+5x+19x^2-25x^3))`
-/

namespace A395339.P5668913182773683691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 11] [1, 5, 19, -25] n

end

end A395339.P5668913182773683691

noncomputable section

/-- A395339: a(n) = (2*n)! * [x^(2*n)] cosh(x) * cos(x)^2.

Offset 0, canonical program `A395339.P5668913182773683691`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395339 (n : ℕ) : ℤ :=
  A395339.P5668913182773683691.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395339.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395396.P11751672268797446085

`C(n, floor(n/2))+n%2-2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395396.P11751672268797446085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.choose n ⌊(n : ℚ) / 2⌋.toNat + n % 2 : ℕ) : ℤ) - 2

end

end A395396.P11751672268797446085

noncomputable section

/-- A395396: a(n) = binomial(n,floor(n/2)) + (n mod 2) - 2.

Offset 0, canonical program `A395396.P11751672268797446085`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, floor(n/2))+n%2-2` (program `A395396.P11751672268797446085`, by `A395396.P11751672268797446085.correct`). Lean does not check the parsing of the name. -/
def A395396 (n : ℕ) : ℤ :=
  A395396.P11751672268797446085.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(n, floor(n/2))+n%2-2` (program `A395396.P11751672268797446085`, by `A395396.P11751672268797446085.correct`). Lean does not check the parsing of the name. -/
def A395396.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395421.P240790419776921196

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=14, a(4)=20`
-/

namespace A395421.P240790419776921196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 14, 20] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A395421.P240790419776921196

noncomputable section

/-- A395421: a(n) = (2*n-3-(-1)^n)*(10*n-1+(-1)^n)/8.

Offset 0, canonical program `A395421.P240790419776921196`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-3-(-1)^n)*(10*n-1+(-1)^n)/8` (program `A395421.P11877085220403644313`, by `A395421.P11877085220403644313.correct`). Lean does not check the parsing of the name. -/
def A395421 (n : ℕ) : ℤ :=
  A395421.P240790419776921196.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n-3-(-1)^n)*(10*n-1+(-1)^n)/8` (program `A395421.P11877085220403644313`, by `A395421.P11877085220403644313.correct`). Lean does not check the parsing of the name. -/
def A395421.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395431.P2289722612649236450

`8*a(n-1)-14*a(n-2)-8*a(n-3)-a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=8`
-/

namespace A395431.P2289722612649236450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 8] fun n a =>
  8 * a (n - 1) - 14 * a (n - 2) - 8 * a (n - 3) - a (n - 4)

end

end A395431.P2289722612649236450

noncomputable section

/-- A395431: Self-convolution of A001076.

Offset 0, canonical program `A395431.P2289722612649236450`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395431 (n : ℕ) : ℤ :=
  A395431.P2289722612649236450.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395431.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395459.P5091416216022985948

`T(n-1,k-1)-(row(n)-col(n))*T(n-1,k)` with `a(0)=1, a(1)=-1, a(2)=2`
-/

namespace A395459.P5091416216022985948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 2] fun n a =>
  SequenceMachineLib.triUpLeft a n - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * SequenceMachineLib.triUp a n

end

end A395459.P5091416216022985948

noncomputable section

/-- A395459: Triangle read by rows, T(1,0)=1, T(n,m) = (-1)^(n+m-1) * (n-2)! * (n+m-1) / m! for n >= 2, 0 <= m <= n-1.

Offset 1, canonical program `A395459.P5091416216022985948`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395459 (n : ℕ) : ℤ :=
  A395459.P5091416216022985948.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395459.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395461.P10196548849711730090

`ogf((6x^3+6x^4+30x^5+78x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A395461.P10196548849711730090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 6, 6, 30, 78] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A395461.P10196548849711730090

noncomputable section

/-- A395461: Expansion of e.g.f. x^3*(1 + x + x^2/2 + x^3/6)*exp(x).

Offset 0, canonical program `A395461.P10196548849711730090`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395461 (n : ℕ) : ℤ :=
  A395461.P10196548849711730090.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395461.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395463.P16345157341292419435

`n*(7^n-1)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395463.P16345157341292419435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((7 ^ n : ℤ) - 1) + 1

end

end A395463.P16345157341292419435

noncomputable section

/-- A395463: a(n) = n*(7^n - 1) + 1.

Offset 0, canonical program `A395463.P16345157341292419435`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(7^n-1)+1` (program `A395463.P16345157341292419435`, by `A395463.P16345157341292419435.correct`). Lean does not check the parsing of the name. -/
def A395463 (n : ℕ) : ℤ :=
  A395463.P16345157341292419435.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(7^n-1)+1` (program `A395463.P16345157341292419435`, by `A395463.P16345157341292419435.correct`). Lean does not check the parsing of the name. -/
def A395463.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395476.P13216408518551934133

`ogf((6x^3+12x^4+42x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A395476.P13216408518551934133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 6, 12, 42] [1, -6, 15, -20, 15, -6, 1] n

end

end A395476.P13216408518551934133

noncomputable section

/-- A395476: Expansion of e.g.f. x^3*(1 + x + x^2/2)*exp(x).

Offset 0, canonical program `A395476.P13216408518551934133`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395476 (n : ℕ) : ℤ :=
  A395476.P13216408518551934133.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395476.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395481.P9155933806148453481

`7*a(n-1)-16*a(n-2)+12*a(n-3)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=4, a(5)=24`
-/

namespace A395481.P9155933806148453481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 4, 24] fun n a =>
  7 * a (n - 1) - 16 * a (n - 2) + 12 * a (n - 3)

end

end A395481.P9155933806148453481

noncomputable section

/-- A395481: Number of derangements of [n] with 2 descents.

Offset 0, canonical program `A395481.P9155933806148453481`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395481 (n : ℕ) : ℤ :=
  A395481.P9155933806148453481.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395481.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395482.P10373570351491827586

`ogf((x^4-4x^5+33x^6-126x^7+156x^8-72x^9)/(1-16x+105x^2-362x^3+692x^4-696x^5+288x^6))`
-/

namespace A395482.P10373570351491827586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1, -4, 33, -126, 156, -72] [1, -16, 105, -362, 692, -696, 288] n

end

end A395482.P10373570351491827586

noncomputable section

/-- A395482: Number of derangements of [n] with 3 descents.

Offset 0, canonical program `A395482.P10373570351491827586`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395482 (n : ℕ) : ℤ :=
  A395482.P10373570351491827586.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395482.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395498.P17645667045044706284

`ogf((4x^4-4x^5+4x^6-12x^7)/(1-7x+13x^2+9x^3-45x^4+15x^5+47x^6-29x^7-16x^8+12x^9))`
-/

namespace A395498.P17645667045044706284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 4, -4, 4, -12] [1, -7, 13, 9, -45, 15, 47, -29, -16, 12] n

end

end A395498.P17645667045044706284

noncomputable section

/-- A395498: Number of derangements of [n] with 2 ascents.

Offset 0, canonical program `A395498.P17645667045044706284`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395498 (n : ℕ) : ℤ :=
  A395498.P17645667045044706284.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395498.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395540.P3552911399672935764

`floor(log2(n+1))+floor(log2(2*(n+1)/3))+3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395540.P3552911399672935764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.log 2 (n + 1) : ℤ) + ⌊Real.logb 2 ((2 * (n + 1) : ℚ) / 3 : ℝ)⌋ + 3

end

end A395540.P3552911399672935764

noncomputable section

/-- A395540: a(n) = floor(log_2(n)) + floor(log_2(2*n/3)) + 3.

Offset 1, canonical program `A395540.P3552911399672935764`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(log2(n+1))+floor(log2(2*(n+1)/3))+3` (program `A395540.P3552911399672935764`, by `A395540.P3552911399672935764.correct`). Lean does not check the parsing of the name. -/
def A395540 (n : ℕ) : ℤ :=
  A395540.P3552911399672935764.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(log2(n+1))+floor(log2(2*(n+1)/3))+3` (program `A395540.P3552911399672935764`, by `A395540.P3552911399672935764.correct`). Lean does not check the parsing of the name. -/
def A395540.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395545.P7616716741486462765

`C(2+row(n), col(n))-T(n-1,k-1)` with `a(0)=1`
-/

namespace A395545.P7616716741486462765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.choose (2 + SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) - SequenceMachineLib.triUpLeft a n

end

end A395545.P7616716741486462765

noncomputable section

/-- A395545: Square array A(n,k), n>=1, k>=1, read by descending antidiagonals A(n,k) = Sum_{i=0..k} binomial(n-i, i)*binomial(k+i, 2*i+1).

Offset 1, canonical program `A395545.P7616716741486462765`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A395545 (n : ℕ) : ℤ :=
  A395545.P7616716741486462765.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A395545.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A395557.P6591345533474583780

`∑{#}[n, C(3*n+2*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395557.P6591345533474583780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (3 * n + 2 * k) k

end

end A395557.P6591345533474583780

noncomputable section

/-- A395557: a(n) = Sum_{k=0..n} binomial(3*n+2*k,k).

Offset 0, canonical program `A395557.P6591345533474583780`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+2*#, #)]` (program `A395557.P6591345533474583780`, by `A395557.P6591345533474583780.correct`). Lean does not check the parsing of the name. -/
def A395557 (n : ℕ) : ℤ :=
  (A395557.P6591345533474583780.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+2*#, #)]` (program `A395557.P6591345533474583780`, by `A395557.P6591345533474583780.correct`). Lean does not check the parsing of the name. -/
def A395557.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395560.P12810589271726075161

`2*(3*n-2)*a(n-1)-(3*n-5)²*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A395560.P12810589271726075161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * ((3 * n : ℤ) - 2) * a (n - 1) - ((3 * n : ℤ) - 5) ^ 2 * a (n - 2)

end

end A395560.P12810589271726075161

noncomputable section

/-- A395560: 1 = Sum_{n>=0} a(n) * x^n * (1 - (3*n+1)*x)^2.

Offset 0, canonical program `A395560.P12810589271726075161`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395560 (n : ℕ) : ℤ :=
  A395560.P12810589271726075161.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395560.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395577.P15864192331152809571

`2*(4*n-3)*a(n-1)-(4*n-7)²*a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A395577.P15864192331152809571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * ((4 * n : ℤ) - 3) * a (n - 1) - ((4 * n : ℤ) - 7) ^ 2 * a (n - 2)

end

end A395577.P15864192331152809571

noncomputable section

/-- A395577: 1 = Sum_{n>=0} a(n) * x^n * (1 - (4*n+1)*x)^2.

Offset 0, canonical program `A395577.P15864192331152809571`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395577 (n : ℕ) : ℤ :=
  A395577.P15864192331152809571.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395577.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395593.P5978937968690005499

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=8, a(2)=64, a(3)=72`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395593.P5978937968690005499
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 8, 64, 72] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A395593.P5978937968690005499

noncomputable section

/-- A395593: a(n) = a(n-1) + a(n-3) + a(n-4), a(0)=1, a(1)=8, a(2)=64, a(3)=72.

Offset 0, canonical program `A395593.P5978937968690005499`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395593.P5978937968690005499`, by `A395593.P5978937968690005499.correct`). Lean does not check the parsing of the name. -/
def A395593 (n : ℕ) : ℤ :=
  (A395593.P5978937968690005499.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395593.P5978937968690005499`, by `A395593.P5978937968690005499.correct`). Lean does not check the parsing of the name. -/
def A395593.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395594.P17449777468984067767

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=9, a(2)=81, a(3)=90`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395594.P17449777468984067767
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 9, 81, 90] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A395594.P17449777468984067767

noncomputable section

/-- A395594: a(n) = a(n-1) + a(n-3) + a(n-4), a(0)=1, a(1)=9, a(2)=81, a(3)=90.

Offset 0, canonical program `A395594.P17449777468984067767`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395594.P17449777468984067767`, by `A395594.P17449777468984067767.correct`). Lean does not check the parsing of the name. -/
def A395594 (n : ℕ) : ℤ :=
  (A395594.P17449777468984067767.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395594.P17449777468984067767`, by `A395594.P17449777468984067767.correct`). Lean does not check the parsing of the name. -/
def A395594.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395604.P13436444673686789590

`(T(n-1,k-1)-T(n-1,k))*col(n)+2*2*T(n-1,k)` with `a(0)=1`
-/

namespace A395604.P13436444673686789590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triCol n : ℤ) + 2 * (2 * SequenceMachineLib.triUp a n)

end

end A395604.P13436444673686789590

noncomputable section

/-- A395604: Triangle read by rows: T(n,k) = Sum_{j=0..k} (-1)^j * binomial(k,j) * (4-j)^n.

Offset 0, canonical program `A395604.P13436444673686789590`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2196 terms. -/
def A395604 (n : ℕ) : ℤ :=
  A395604.P13436444673686789590.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2196 terms. -/
def A395604.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A395607.P18184942053276312114

`a(n-1)+a(n-3)+a(n-4)` with `a(0)=1, a(1)=6, a(2)=36, a(3)=42`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395607.P18184942053276312114
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 36, 42] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4)

end

end A395607.P18184942053276312114

noncomputable section

/-- A395607: a(n) = a(n-1) + a(n-3) + a(n-4), a(0) = 1, a(1) = 6, a(2) = 36, a(3) = 42.

Offset 0, canonical program `A395607.P18184942053276312114`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395607.P18184942053276312114`, by `A395607.P18184942053276312114.correct`). Lean does not check the parsing of the name. -/
def A395607 (n : ℕ) : ℤ :=
  (A395607.P18184942053276312114.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)+a(n-4)` (program `A395607.P18184942053276312114`, by `A395607.P18184942053276312114.correct`). Lean does not check the parsing of the name. -/
def A395607.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395611.P9717975820669745058

`(row(n)+1-col(n))*C(row(n), col(n))*(row(n)+1)^(col(n)-1)`
-/

namespace A395611.P9717975820669745058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ) : ℚ) * (SequenceMachineLib.triRow n + 1 : ℚ) ^ ((SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)

end

end A395611.P9717975820669745058

noncomputable section

/-- A395611: Triangle read by rows: coefficients of (1+x)*(1+(n+1)*x)^(n-1).

Offset 0, canonical program `A395611.P9717975820669745058`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395611 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395611.P9717975820669745058.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395611.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395612.P8243570740415337759

`∑{#}[n, C(n, #)*C(4*n, n+2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395612.P8243570740415337759
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.choose (4 * n) (n + 2 * k)

end

end A395612.P8243570740415337759

noncomputable section

/-- A395612: a(n) = Sum_{k=0..n} binomial(n,k) * binomial(4*n,n+2*k).

Offset 0, canonical program `A395612.P8243570740415337759`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)*C(4*n, n+2*#)]` (program `A395612.P8243570740415337759`, by `A395612.P8243570740415337759.correct`). Lean does not check the parsing of the name. -/
def A395612 (n : ℕ) : ℤ :=
  (A395612.P8243570740415337759.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)*C(4*n, n+2*#)]` (program `A395612.P8243570740415337759`, by `A395612.P8243570740415337759.correct`). Lean does not check the parsing of the name. -/
def A395612.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395613.P4156374987893069845

`∑{#}[floor(2*n/3), C(n, #)*C(3*n, n+3*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395613.P4156374987893069845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n : ℚ) / 3⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k * Nat.choose (3 * n) (n + 3 * k)

end

end A395613.P4156374987893069845

noncomputable section

/-- A395613: a(n) = Sum_{k=0..floor(2*n/3)} binomial(n,k) * binomial(3*n,n+3*k).

Offset 0, canonical program `A395613.P4156374987893069845`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(n, #)*C(3*n, n+3*#)]` (program `A395613.P4156374987893069845`, by `A395613.P4156374987893069845.correct`). Lean does not check the parsing of the name. -/
def A395613 (n : ℕ) : ℤ :=
  (A395613.P4156374987893069845.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(n, #)*C(3*n, n+3*#)]` (program `A395613.P4156374987893069845`, by `A395613.P4156374987893069845.correct`). Lean does not check the parsing of the name. -/
def A395613.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395614.P2888149418779495355

`∑{#}[floor(n/4), C(n, #)*C(2*n, n+4*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395614.P2888149418779495355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k * Nat.choose (2 * n) (n + 4 * k)

end

end A395614.P2888149418779495355

noncomputable section

/-- A395614: a(n) = Sum_{k=0..floor(n/4)} binomial(n,k) * binomial(2*n,n+4*k).

Offset 0, canonical program `A395614.P2888149418779495355`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(n, #)*C(2*n, n+4*#)]` (program `A395614.P2888149418779495355`, by `A395614.P2888149418779495355.correct`). Lean does not check the parsing of the name. -/
def A395614 (n : ℕ) : ℤ :=
  (A395614.P2888149418779495355.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(n, #)*C(2*n, n+4*#)]` (program `A395614.P2888149418779495355`, by `A395614.P2888149418779495355.correct`). Lean does not check the parsing of the name. -/
def A395614.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395628.P10171134918520284731

`(n+1)!*(n-1)!/a(n-1)` with `a(0)=1`
-/

namespace A395628.P10171134918520284731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Nat.factorial (n + 1) * Nat.factorial ((n : ℤ) - 1).toNat : ℚ) / a (n - 1)

end

end A395628.P10171134918520284731

noncomputable section

/-- A395628: a(n) = f(n+1) * n! where f(n) = n/f(n-1), f(1) = 1.

Offset 0, canonical program `A395628.P10171134918520284731`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395628 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395628.P10171134918520284731.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395628.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395659.P5670257491155938374

`∑{#}[n, 3^#*C(#+3, 3)*C(4*n+4, n-#)]`
-/

namespace A395659.P5670257491155938374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose (k + 3) 3 * Nat.choose (4 * n + 4) ((n : ℤ) - (k : ℤ)).toNat

end

end A395659.P5670257491155938374

noncomputable section

/-- A395659: Expansion of (Sum_{k>=0} binomial(4*k,k) * x^k)^5.

Offset 0, canonical program `A395659.P5670257491155938374`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395659 (n : ℕ) : ℤ :=
  (A395659.P5670257491155938374.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395659.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395660.P12598014715381375519

`∑{#}[n, 4^#*C(#+4, 4)*C(5*n+5, n-#)]`
-/

namespace A395660.P12598014715381375519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (k + 4) 4 * Nat.choose (5 * n + 5) ((n : ℤ) - (k : ℤ)).toNat

end

end A395660.P12598014715381375519

noncomputable section

/-- A395660: Expansion of (Sum_{k>=0} binomial(5*k,k) * x^k)^6.

Offset 0, canonical program `A395660.P12598014715381375519`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395660 (n : ℕ) : ℤ :=
  (A395660.P12598014715381375519.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395660.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395664.P14826177624578623082

`∑{#}[n, 3^#*C(#+2, 2)*C(4*n+4, n-#)]`
-/

namespace A395664.P14826177624578623082
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose (k + 2) 2 * Nat.choose (4 * n + 4) ((n : ℤ) - (k : ℤ)).toNat

end

end A395664.P14826177624578623082

noncomputable section

/-- A395664: Expansion of g^5/(4-3*g)^4, where g = 1+x*g^4 is the g.f. of A002293.

Offset 0, canonical program `A395664.P14826177624578623082`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395664 (n : ℕ) : ℤ :=
  (A395664.P14826177624578623082.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395664.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395665.P13314228167275503570

`∑{#}[n, 4^#*C(#+2, 2)*C(5*n+5, n-#)]`
-/

namespace A395665.P13314228167275503570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (k + 2) 2 * Nat.choose (5 * n + 5) ((n : ℤ) - (k : ℤ)).toNat

end

end A395665.P13314228167275503570

noncomputable section

/-- A395665: Expansion of g^6/(5-4*g)^4, where g = 1+x*g^5 is the g.f. of A002294.

Offset 0, canonical program `A395665.P13314228167275503570`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395665 (n : ℕ) : ℤ :=
  (A395665.P13314228167275503570.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395665.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395667.P3574920679072585039

`∑{#}[n, 6^#*C(#+2, 2)*C(7*n+7, n-#)]`
-/

namespace A395667.P3574920679072585039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 6 ^ k * Nat.choose (k + 2) 2 * Nat.choose (7 * n + 7) ((n : ℤ) - (k : ℤ)).toNat

end

end A395667.P3574920679072585039

noncomputable section

/-- A395667: Expansion of g^8/(7-6*g)^4, where g = 1+x*g^7 is the g.f. of A002296.

Offset 0, canonical program `A395667.P3574920679072585039`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395667 (n : ℕ) : ℤ :=
  (A395667.P3574920679072585039.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395667.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395701.P16713284021052508335

`C(row(n), col(n))*col(n)^col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A395701.P16713284021052508335
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) * SequenceMachineLib.triCol n ^ SequenceMachineLib.triCol n

end

end A395701.P16713284021052508335

noncomputable section

/-- A395701: Triangle read by rows: T(n, k) = binomial(n, k) * k^k.

Offset 0, canonical program `A395701.P16713284021052508335`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))*col(n)^col(n)` (program `A395701.P16713284021052508335`, by `A395701.P16713284021052508335.correct`). Lean does not check the parsing of the name. -/
def A395701 (n : ℕ) : ℤ :=
  (A395701.P16713284021052508335.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(row(n), col(n))*col(n)^col(n)` (program `A395701.P16713284021052508335`, by `A395701.P16713284021052508335.correct`). Lean does not check the parsing of the name. -/
def A395701.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A395735.P5281444884193598993

`∑{#}[n, 4^#*C(#+2, 2)*C(5*n+3, n-#)]`
-/

namespace A395735.P5281444884193598993
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (k + 2) 2 * Nat.choose (5 * n + 3) ((n : ℤ) - (k : ℤ)).toNat

end

end A395735.P5281444884193598993

noncomputable section

/-- A395735: Expansion of (Sum_{k>=0} binomial(5*k,k) * x^k)^4.

Offset 0, canonical program `A395735.P5281444884193598993`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395735 (n : ℕ) : ℤ :=
  (A395735.P5281444884193598993.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395735.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395736.P794965471441195686

`∑{#}[n, 4^#*C(#+3, 3)*C(5*n+4, n-#)]`
-/

namespace A395736.P794965471441195686
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (k + 3) 3 * Nat.choose (5 * n + 4) ((n : ℤ) - (k : ℤ)).toNat

end

end A395736.P794965471441195686

noncomputable section

/-- A395736: Expansion of (Sum_{k>=0} binomial(5*k,k) * x^k)^5.

Offset 0, canonical program `A395736.P794965471441195686`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395736 (n : ℕ) : ℤ :=
  (A395736.P794965471441195686.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395736.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395764.P2673545311112463722

`∑{#}[2*n, (-1)^#*C(2*n, #)*(3*n-#)!]`
-/

namespace A395764.P2673545311112463722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (2 * n) k : ℤ) * (Nat.factorial ((3 * n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A395764.P2673545311112463722

noncomputable section

/-- A395764: First column of the triangular array with T(0, m) = m! and T(n, m) = T(n - 1, m + 3) - 2*T(n - 1, m + 2) + T(n - 1, m + 1).

Offset 0, canonical program `A395764.P2673545311112463722`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395764 (n : ℕ) : ℤ :=
  A395764.P2673545311112463722.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395764.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395765.P4578919165227301791

`∑{#}[n, (-1)^#*C(n, #)*(3*n-#)!]`
-/

namespace A395765.P4578919165227301791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose n k : ℤ) * (Nat.factorial ((3 * n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A395765.P4578919165227301791

noncomputable section

/-- A395765: First column of the triangular array with T(0, m) = m! and T(n, m) = T(n - 1, m + 3) - T(n - 1, m + 2).

Offset 0, canonical program `A395765.P4578919165227301791`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395765 (n : ℕ) : ℤ :=
  A395765.P4578919165227301791.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395765.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395767.P11376683604113877630

`ogf((1+x-2x^2+2x^3)/(1-2x-4x^2+8x^3))`
-/

namespace A395767.P11376683604113877630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -2, 2] [1, -2, -4, 8] n

end

end A395767.P11376683604113877630

noncomputable section

/-- A395767: Minimal value of p(1) + Sum_{i=2...n} p(i-1)*p(i), as p ranges over all permutations of powers of 2 {1,2,4,...,2^(n-1)}.

Offset 1, canonical program `A395767.P11376683604113877630`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395767 (n : ℕ) : ℤ :=
  A395767.P11376683604113877630.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395767.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395770.P6015351463328075151

`ogf((2x+2x^2-2x^3)/(1-2x-4x^2+8x^3))`
-/

namespace A395770.P6015351463328075151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, -2] [1, -2, -4, 8] n

end

end A395770.P6015351463328075151

noncomputable section

/-- A395770: Minimal value of Sum_{i=1..n-1} p(i)*p(i+1), as p ranges over all permutations of powers of 2 {1,2,4,...,2^(n-1)}.

Offset 1, canonical program `A395770.P6015351463328075151`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395770 (n : ℕ) : ℤ :=
  A395770.P6015351463328075151.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395770.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395779.P17527892518995673863

`∑{#}[n, (#+1)*3^#*C(3*n+3-#, n-#)]`
-/

namespace A395779.P17527892518995673863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * 3 ^ k * Nat.choose ((3 * n + 3 : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (k : ℤ)).toNat

end

end A395779.P17527892518995673863

noncomputable section

/-- A395779: Expansion of (Sum_{k>=0} binomial(3*k+1,k) * x^k)^3.

Offset 0, canonical program `A395779.P17527892518995673863`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395779 (n : ℕ) : ℤ :=
  (A395779.P17527892518995673863.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395779.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395780.P14412010587137782713

`∑{#}[n, 2^#*C(#+2, 2)*C(3*n+7, n-#)]`
-/

namespace A395780.P14412010587137782713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * Nat.choose (k + 2) 2 * Nat.choose (3 * n + 7) ((n : ℤ) - (k : ℤ)).toNat

end

end A395780.P14412010587137782713

noncomputable section

/-- A395780: Expansion of (Sum_{k>=0} binomial(3*k+1,k) * x^k)^4.

Offset 0, canonical program `A395780.P14412010587137782713`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395780 (n : ℕ) : ℤ :=
  (A395780.P14412010587137782713.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395780.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395781.P17508458645405075796

`∑{#}[n, (#+1)*4^#*C(4*n+3-#, n-#)]`
-/

namespace A395781.P17508458645405075796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * 4 ^ k * Nat.choose ((4 * n + 3 : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (k : ℤ)).toNat

end

end A395781.P17508458645405075796

noncomputable section

/-- A395781: Expansion of (Sum_{k>=0} binomial(4*k+1,k) * x^k)^3.

Offset 0, canonical program `A395781.P17508458645405075796`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395781 (n : ℕ) : ℤ :=
  (A395781.P17508458645405075796.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395781.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395782.P6923194367833627499

`∑{#}[n, 3^#*C(#+2, 2)*C(4*n+7, n-#)]`
-/

namespace A395782.P6923194367833627499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose (k + 2) 2 * Nat.choose (4 * n + 7) ((n : ℤ) - (k : ℤ)).toNat

end

end A395782.P6923194367833627499

noncomputable section

/-- A395782: Expansion of (Sum_{k>=0} binomial(4*k+1,k) * x^k)^4.

Offset 0, canonical program `A395782.P6923194367833627499`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395782 (n : ℕ) : ℤ :=
  (A395782.P6923194367833627499.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395782.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395783.P18438307682850857593

`∑{#}[n, (#+1)*2^#*C(3*n+8, n-#)]`
-/

namespace A395783.P18438307682850857593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * 2 ^ k * Nat.choose (3 * n + 8) ((n : ℤ) - (k : ℤ)).toNat

end

end A395783.P18438307682850857593

noncomputable section

/-- A395783: Expansion of (Sum_{k>=0} binomial(3*k+2,k) * x^k)^3.

Offset 0, canonical program `A395783.P18438307682850857593`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395783 (n : ℕ) : ℤ :=
  (A395783.P18438307682850857593.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395783.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395785.P1011992714725669051

`∑{#}[n, 3^#*C(#+2, 2)*C(3*n+8-#, n-#)]`
-/

namespace A395785.P1011992714725669051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose (k + 2) 2 * Nat.choose ((3 * n + 8 : ℤ) - (k : ℤ)).toNat ((n : ℤ) - (k : ℤ)).toNat

end

end A395785.P1011992714725669051

noncomputable section

/-- A395785: Expansion of (Sum_{k>=0} binomial(3*k+2,k) * x^k)^4.

Offset 0, canonical program `A395785.P1011992714725669051`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395785 (n : ℕ) : ℤ :=
  (A395785.P1011992714725669051.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395785.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395786.P4995401195458364813

`∑{#}[n, (#+1)*3^#*C(4*n+8, n-#)]`
-/

namespace A395786.P4995401195458364813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1) * 3 ^ k * Nat.choose (4 * n + 8) ((n : ℤ) - (k : ℤ)).toNat

end

end A395786.P4995401195458364813

noncomputable section

/-- A395786: Expansion of (Sum_{k>=0} binomial(4*k+2,k) * x^k)^3.

Offset 0, canonical program `A395786.P4995401195458364813`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395786 (n : ℕ) : ℤ :=
  (A395786.P4995401195458364813.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395786.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395787.P18127278295350292329

`∑{#}[n, 3^#*C(#+2, 2)*C(4*n+11, n-#)]`
-/

namespace A395787.P18127278295350292329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose (k + 2) 2 * Nat.choose (4 * n + 11) ((n : ℤ) - (k : ℤ)).toNat

end

end A395787.P18127278295350292329

noncomputable section

/-- A395787: Expansion of (Sum_{k>=0} binomial(4*k+2,k) * x^k)^4.

Offset 0, canonical program `A395787.P18127278295350292329`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395787 (n : ℕ) : ℤ :=
  (A395787.P18127278295350292329.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395787.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395813.P11902416282784165986

`(10*n²-10*n+3)*a(n-1)-9*(n-1)^4*a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A395813.P11902416282784165986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  ((10 * n ^ 2 : ℤ) - (10 * n : ℤ) + 3) * a (n - 1) - 9 * ((n : ℤ) - 1) ^ 4 * a (n - 2)

end

end A395813.P11902416282784165986

noncomputable section

/-- A395813: Number of perfect matchings in the complete 4-partite graph K_{n,n,n,n}.

Offset 0, canonical program `A395813.P11902416282784165986`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395813 (n : ℕ) : ℤ :=
  A395813.P11902416282784165986.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395813.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395815.P4122459993557326812

`((2*n)!/n!)^3`
-/

namespace A395815.P4122459993557326812
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (2 * n) : ℚ) / (Nat.factorial n : ℚ)) ^ 3

end

end A395815.P4122459993557326812

noncomputable section

/-- A395815: Number of perfect matchings in the complete tripartite graph K_{2n,2n,2n}.

Offset 0, canonical program `A395815.P4122459993557326812`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395815 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395815.P4122459993557326812.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395815.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395822.P4184873766019434530

`ogf((x-3x^2-4x^3+10x^4+8x^5)/(1-4x-4x^2+16x^3))`
-/

namespace A395822.P4184873766019434530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -3, -4, 10, 8] [1, -4, -4, 16] n

end

end A395822.P4184873766019434530

noncomputable section

/-- A395822: Degree of the minimal polynomial whose root is the square of the sidelength of the largest n-cube that fits inside a unit (n+1)-cube.

Offset 0, canonical program `A395822.P4184873766019434530`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395822 (n : ℕ) : ℤ :=
  A395822.P4184873766019434530.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395822.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395830.P2485502439783120490

`ogf(x^2/(1-31x+225x^2+240x^3))`
-/

namespace A395830.P2485502439783120490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -31, 225, 240] n

end

end A395830.P2485502439783120490

noncomputable section

/-- A395830: Number of hexadecimal strings of length n that contain a specific string xx (where x is a single digit).

Offset 0, canonical program `A395830.P2485502439783120490`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395830 (n : ℕ) : ℤ :=
  A395830.P2485502439783120490.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395830.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395831.P5367024056611957966

`ogf((1+x)/(1-7x-7x^2))`
-/

namespace A395831.P5367024056611957966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -7, -7] n

end

end A395831.P5367024056611957966

noncomputable section

/-- A395831: Number of octal strings of length n that do not contain a specific string xx (where x is a single digit).

Offset 0, canonical program `A395831.P5367024056611957966`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395831 (n : ℕ) : ℤ :=
  A395831.P5367024056611957966.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395831.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395832.P1538237766821388229

`ogf((1+x)/(1-15x-15x^2))`
-/

namespace A395832.P1538237766821388229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, -15, -15] n

end

end A395832.P1538237766821388229

noncomputable section

/-- A395832: Number of hexadecimal strings of length n that do not contain a specific string xx (where x is a single digit).

Offset 0, canonical program `A395832.P1538237766821388229`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395832 (n : ℕ) : ℤ :=
  A395832.P1538237766821388229.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395832.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395839.P5228573350943917225

`10*C(2*n+2, n)/(n+1)-C(2*n+1, n)/(2*n+1)`
-/

namespace A395839.P5228573350943917225
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 * Nat.choose (2 * n + 2) n : ℚ) / (n + 1 : ℚ) - (Nat.choose (2 * n + 1) n : ℚ) / (2 * n + 1 : ℚ)

end

end A395839.P5228573350943917225

noncomputable section

/-- A395839: G.f. 10*C(x)^2 - C(x), where C(x) = 1 + x*C(x)^2 is the g.f. of the Catalan numbers (A000108).

Offset 0, canonical program `A395839.P5228573350943917225`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395839 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395839.P5228573350943917225.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395839.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395902.P12719724737628338068

`ogf(x^3/(1-12x+45x^2-40x^3-45x^4-12x^5-x^6))`
-/

namespace A395902.P12719724737628338068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1] [1, -12, 45, -40, -45, -12, -1] n

end

end A395902.P12719724737628338068

noncomputable section

/-- A395902: Triple convolution of the modified Fibonacci sequence F(3n)/2 (A001076).

Offset 0, canonical program `A395902.P12719724737628338068`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395902 (n : ℕ) : ℤ :=
  A395902.P12719724737628338068.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395902.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395908.P13993909786748262097

`n*(n+1)*(n+2)*(n+3)*(n+5)*(n+8)/48`
-/

namespace A395908.P13993909786748262097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) * (n + 2) * (n + 3) * (n + 5) * (n + 8) : ℚ) / 48

end

end A395908.P13993909786748262097

noncomputable section

/-- A395908: Series expansion of (27*x - 14*x^2 + 2*x^3) / (1 - x)^7.

Offset 0, canonical program `A395908.P13993909786748262097`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395908 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395908.P13993909786748262097.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395908.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395933.P16884302019947846580

`2*a(n-1)-2*a(n-3)+2*a(n-4)-a(n-6)` with `a(0)=2, a(1)=4, a(2)=2, a(3)=8, a(4)=12, a(5)=22`
-/

namespace A395933.P16884302019947846580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 2, 8, 12, 22] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + 2 * a (n - 4) - a (n - 6)

end

end A395933.P16884302019947846580

noncomputable section

/-- A395933: Number of fixed points of the longest-run operator with radius 2 on binary configurations of the cycle graph C_n.

Offset 1, canonical program `A395933.P16884302019947846580`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395933 (n : ℕ) : ℤ :=
  A395933.P16884302019947846580.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395933.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395947.P7316245981973091337

`(2*(n+1)-1)*(3^(2*(n+1)-2)-1)/4`
-/

namespace A395947.P7316245981973091337
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * (n + 1) : ℤ) - 1 : ℚ) * ((3 : ℚ) ^ ((2 * (n + 1) : ℤ) - 2 : ℤ) - 1) / 4

end

end A395947.P7316245981973091337

noncomputable section

/-- A395947: Expansion of e.g.f.: x*sinh(x)^2*cosh(x) (odd powers only).

Offset 1, canonical program `A395947.P7316245981973091337`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395947 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A395947.P7316245981973091337.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A395947.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A395948.P12794132619196995956

`4*a(n-1)+4*a(n-2)-16*a(n-3)` with `a(0)=0, a(1)=0, a(2)=2, a(3)=6`
-/

namespace A395948.P12794132619196995956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 2, 6] fun n a =>
  4 * a (n - 1) + 4 * a (n - 2) - 16 * a (n - 3)

end

end A395948.P12794132619196995956

noncomputable section

/-- A395948: Expansion of e.g.f. sinh(x)^2*cosh(x)*exp(x).

Offset 0, canonical program `A395948.P12794132619196995956`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A395948 (n : ℕ) : ℤ :=
  A395948.P12794132619196995956.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 168 terms. -/
def A395948.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396059.P9001877094237801459

`xor(2*n, floor(n/2))`
-/

namespace A396059.P9001877094237801459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n : ℤ) ⌊(n : ℚ) / 2⌋

end

end A396059.P9001877094237801459

noncomputable section

/-- A396059: a(n) is the action of "Rule 90" elementary cellular automaton on the binary representation of n if the cells may only expand into the significant bit.

Offset 0, canonical program `A396059.P9001877094237801459`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396059 (n : ℕ) : ℤ :=
  A396059.P9001877094237801459.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396059.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396065.P15859994651627376683

`C(n+1, 2)*a(n-1)+C(n+1, 3)*a(n-2)+C(n+1, 4)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=4`
-/

namespace A396065.P15859994651627376683
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 4] fun n a =>
  Nat.choose (n + 1) 2 * a (n - 1) + Nat.choose (n + 1) 3 * a (n - 2) + Nat.choose (n + 1) 4 * a (n - 3)

end

end A396065.P15859994651627376683

noncomputable section

/-- A396065: The total number of at-most-4-furcating labeled histories that can be constructed for n labeled leaves.

Offset 1, canonical program `A396065.P15859994651627376683`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396065 (n : ℕ) : ℤ :=
  (A396065.P15859994651627376683.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396065.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396073.P3494542612140640641

`comp[∑[∑{d}[n, ceil(1/#)]]]`
-/

namespace A396073.P3494542612140640641
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f3 n), ⌈1 / (d : ℚ)⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A396073.P3494542612140640641

noncomputable section

/-- A396073: Numbers not of the form Sum_{k=1..m} floor(m/k).

Offset 1, canonical program `A396073.P3494542612140640641`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396073 (n : ℕ) : ℤ :=
  (A396073.P3494542612140640641.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396073.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396111.P7594967389268569643

`(n^4)%(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396111.P7594967389268569643
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 4 % (2 * n + 1)

end

end A396111.P7594967389268569643

noncomputable section

/-- A396111: a(n) = n^4 mod (2*n+1).

Offset 0, canonical program `A396111.P7594967389268569643`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^4)%(2*n+1)` (program `A396111.P7594967389268569643`, by `A396111.P7594967389268569643.correct`). Lean does not check the parsing of the name. -/
def A396111 (n : ℕ) : ℤ :=
  (A396111.P7594967389268569643.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n^4)%(2*n+1)` (program `A396111.P7594967389268569643`, by `A396111.P7594967389268569643.correct`). Lean does not check the parsing of the name. -/
def A396111.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396152.P13248214911873048844

`ogf(x^3/(1-11x+25x^2+25x^3+30x^4))`
-/

namespace A396152.P13248214911873048844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1] [1, -11, 25, 25, 30] n

end

end A396152.P13248214911873048844

noncomputable section

/-- A396152: a(n) is the number of possible outcomes having a run of 3 or more sixes when a die is rolled n times.

Offset 0, canonical program `A396152.P13248214911873048844`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396152 (n : ℕ) : ℤ :=
  A396152.P13248214911873048844.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396152.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396153.P2234032032696374607

`ogf(x^4/(1-11x+25x^2+25x^3+25x^4+30x^5))`
-/

namespace A396153.P2234032032696374607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -11, 25, 25, 25, 30] n

end

end A396153.P2234032032696374607

noncomputable section

/-- A396153: a(n) is the number of possible outcomes having a run of 4 or more sixes when a die is rolled n times.

Offset 0, canonical program `A396153.P2234032032696374607`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396153 (n : ℕ) : ℤ :=
  A396153.P2234032032696374607.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396153.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396154.P7405258141454317451

`ogf(x^5/(1-11x+25x^2+25x^3+25x^4+25x^5+30x^6))`
-/

namespace A396154.P7405258141454317451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 1] [1, -11, 25, 25, 25, 25, 30] n

end

end A396154.P7405258141454317451

noncomputable section

/-- A396154: a(n) is the number of possible outcomes having a run of 5 or more sixes when a die is rolled n times.

Offset 0, canonical program `A396154.P7405258141454317451`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396154 (n : ℕ) : ℤ :=
  A396154.P7405258141454317451.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396154.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396155.P6670983181732114599

`ogf(x^6/(1-11x+25x^2+25x^3+25x^4+25x^5+25x^6+30x^7))`
-/

namespace A396155.P6670983181732114599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -11, 25, 25, 25, 25, 25, 30] n

end

end A396155.P6670983181732114599

noncomputable section

/-- A396155: a(n) is the number of possible outcomes having a run of 6 or more sixes when a die is rolled n times.

Offset 0, canonical program `A396155.P6670983181732114599`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396155 (n : ℕ) : ℤ :=
  A396155.P6670983181732114599.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396155.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396156.P16466360952567262097

`ogf(x^7/(1-11x+25x^2+25x^3+25x^4+25x^5+25x^6+25x^7+30x^8))`
-/

namespace A396156.P16466360952567262097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 0, 1] [1, -11, 25, 25, 25, 25, 25, 25, 30] n

end

end A396156.P16466360952567262097

noncomputable section

/-- A396156: a(n) is the number of possible outcomes having a run of 7 or more sixes when a die is rolled n times.

Offset 0, canonical program `A396156.P16466360952567262097`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396156 (n : ℕ) : ℤ :=
  A396156.P16466360952567262097.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396156.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396161.P5884743478724773343

`∑{#}[n, (-1)^(n-#)*C(n, #)*(2*n+#)^(2*n+#)]`
-/

namespace A396161.P5884743478724773343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * ((2 * n + k) ^ (2 * n + k) : ℚ)

end

end A396161.P5884743478724773343

noncomputable section

/-- A396161: First column of the triangular array with T(0, m) = m^m and T(n, m) = T(n - 1, m + 3) - T(n - 1, m + 2).

Offset 0, canonical program `A396161.P5884743478724773343`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396161 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396161.P5884743478724773343.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396161.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396162.P15112988153262471535

`∑{#}[2*n, (-1)^#*C(2*n, #)*(n+#)^(n+#)]`
-/

namespace A396162.P15112988153262471535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (2 * n) k : ℤ) * ((n + k) ^ (n + k) : ℤ)

end

end A396162.P15112988153262471535

noncomputable section

/-- A396162: First column of the triangular array with T(0, m) = m^m and T(n, m) = T(n - 1, m + 3) - 2*T(n - 1, m + 2) + T(n - 1, m + 1).

Offset 0, canonical program `A396162.P15112988153262471535`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396162 (n : ℕ) : ℤ :=
  A396162.P15112988153262471535.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396162.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396179.P6313024239879174676

`comp[∑[floor(n/8)]]`
-/

namespace A396179.P6313024239879174676
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 8⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A396179.P6313024239879174676

noncomputable section

/-- A396179: Positive integers not in A008726.

Offset 1, canonical program `A396179.P6313024239879174676`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396179 (n : ℕ) : ℤ :=
  (A396179.P6313024239879174676.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396179.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396199.P13714647059472639932

`(n+1)*(2^(n+1)-C(n, floor(n/2)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396199.P13714647059472639932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((2 ^ (n + 1) : ℤ) - (Nat.choose n ⌊(n : ℚ) / 2⌋.toNat : ℤ))

end

end A396199.P13714647059472639932

noncomputable section

/-- A396199: a(n) = (n + 1)*(2^(n + 1) - binomial(n, floor(n / 2))), row sums of A396200.

Offset 0, canonical program `A396199.P13714647059472639932`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(2^(n+1)-C(n, floor(n/2)))` (program `A396199.P13714647059472639932`, by `A396199.P13714647059472639932.correct`). Lean does not check the parsing of the name. -/
def A396199 (n : ℕ) : ℤ :=
  A396199.P13714647059472639932.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(2^(n+1)-C(n, floor(n/2)))` (program `A396199.P13714647059472639932`, by `A396199.P13714647059472639932.correct`). Lean does not check the parsing of the name. -/
def A396199.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396201.P2362147857527105902

`a(n-2)-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A396201.P2362147857527105902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) - a (n - 1)

end

end A396201.P2362147857527105902

noncomputable section

/-- A396201: a(x) = psi * phi^(-x) + (1 - psi) * (-phi)^x, where phi = (1 + sqrt(5)) / 2 and psi = phi^4 / sqrt(5) - 1, evaluated at the nonnegative integers.

Offset 0, canonical program `A396201.P2362147857527105902`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. -/
def A396201 (n : ℕ) : ℤ :=
  A396201.P2362147857527105902.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 479 terms. -/
def A396201.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396224.P16898950422535949167

`n!^5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396224.P16898950422535949167
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 5

end

end A396224.P16898950422535949167

noncomputable section

/-- A396224: a(n) = (n!)^5.

Offset 0, canonical program `A396224.P16898950422535949167`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^5` (program `A396224.P16898950422535949167`, by `A396224.P16898950422535949167.correct`). Lean does not check the parsing of the name. -/
def A396224 (n : ℕ) : ℤ :=
  (A396224.P16898950422535949167.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^5` (program `A396224.P16898950422535949167`, by `A396224.P16898950422535949167.correct`). Lean does not check the parsing of the name. -/
def A396224.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396225.P17083938129874257036

`n!^6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396225.P17083938129874257036
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 6

end

end A396225.P17083938129874257036

noncomputable section

/-- A396225: a(n) = (n!)^6.

Offset 0, canonical program `A396225.P17083938129874257036`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^6` (program `A396225.P17083938129874257036`, by `A396225.P17083938129874257036.correct`). Lean does not check the parsing of the name. -/
def A396225 (n : ℕ) : ℤ :=
  (A396225.P17083938129874257036.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^6` (program `A396225.P17083938129874257036`, by `A396225.P17083938129874257036.correct`). Lean does not check the parsing of the name. -/
def A396225.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396226.P3569638910496407692

`n!^7`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396226.P3569638910496407692
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n ^ 7

end

end A396226.P3569638910496407692

noncomputable section

/-- A396226: a(n) = (n!)^7.

Offset 0, canonical program `A396226.P3569638910496407692`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^7` (program `A396226.P3569638910496407692`, by `A396226.P3569638910496407692.correct`). Lean does not check the parsing of the name. -/
def A396226 (n : ℕ) : ℤ :=
  (A396226.P3569638910496407692.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!^7` (program `A396226.P3569638910496407692`, by `A396226.P3569638910496407692.correct`). Lean does not check the parsing of the name. -/
def A396226.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396232.P8331361821293475366

`ogf((1+x+3x^2+5x^3+10x^4)/(1-2x+x^2))`
-/

namespace A396232.P8331361821293475366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3, 5, 10] [1, -2, 1] n

end

end A396232.P8331361821293475366

noncomputable section

/-- A396232: The smallest amount which cannot be made with fewer than n Indian coins.

Offset 1, canonical program `A396232.P8331361821293475366`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396232 (n : ℕ) : ℤ :=
  A396232.P8331361821293475366.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396232.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396236.P18402109175986010435

`and(1-n, n²)`
-/

namespace A396236.P18402109175986010435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 - (n : ℤ)) (n ^ 2 : ℤ)

end

end A396236.P18402109175986010435

noncomputable section

/-- A396236: a(n) = n^2 AND NOT n.

Offset 0, canonical program `A396236.P18402109175986010435`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396236 (n : ℕ) : ℤ :=
  A396236.P18402109175986010435.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396236.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396238.P14789720725247753536

`ogf((1-11x+45x^2-88x^3+88x^4-45x^5+11x^6-x^7)/(1-15x+83x^2-220x^3+303x^4-220x^5+83x^6-15x^7+x^8))`
-/

namespace A396238.P14789720725247753536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -11, 45, -88, 88, -45, 11, -1] [1, -15, 83, -220, 303, -220, 83, -15, 1] n

end

end A396238.P14789720725247753536

noncomputable section

/-- A396238: a(n) = Sum_{i=0..n} Sum_{j=0..i} Sum_{k=0..j} binomial(n+i,2*i) * binomial(i+j,2*j) * binomial(j+k,2*k).

Offset 0, canonical program `A396238.P14789720725247753536`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396238 (n : ℕ) : ℤ :=
  A396238.P14789720725247753536.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396238.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396241.P974337575163626672

`ogf((1-14x+75x^2-196x^3+269x^4-196x^5+75x^6-14x^7+x^8)/(1-15x+83x^2-220x^3+303x^4-220x^5+83x^6-15x^7+x^8))`
-/

namespace A396241.P974337575163626672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -14, 75, -196, 269, -196, 75, -14, 1] [1, -15, 83, -220, 303, -220, 83, -15, 1] n

end

end A396241.P974337575163626672

noncomputable section

/-- A396241: Expansion of 1 / (1 - B(B(B(x)))), where B(x) = x/(1-x)^2.

Offset 0, canonical program `A396241.P974337575163626672`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396241 (n : ℕ) : ℤ :=
  A396241.P974337575163626672.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396241.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396242.P16264595034432950908

`ogf((1-12x+57x^2-139x^3+195x^4-174x^5+102x^6-39x^7+9x^8-x^9)/(1-13x+63x^2-154x^3+215x^4-189x^5+108x^6-40x^7+9x^8-x^9))`
-/

namespace A396242.P16264595034432950908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -12, 57, -139, 195, -174, 102, -39, 9, -1] [1, -13, 63, -154, 215, -189, 108, -40, 9, -1] n

end

end A396242.P16264595034432950908

noncomputable section

/-- A396242: Expansion of 1 / (1 - B(B(x))), where B(x) = x/(1-x)^3.

Offset 0, canonical program `A396242.P16264595034432950908`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396242 (n : ℕ) : ℤ :=
  A396242.P16264595034432950908.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396242.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396257.P15936634037170540528

`5*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=12, a(2)=54`
-/

namespace A396257.P15936634037170540528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12, 54] fun n a =>
  5 * a (n - 1) - 2 * a (n - 2)

end

end A396257.P15936634037170540528

noncomputable section

/-- A396257: Number of n X 3 arrays over {0,1,2} such that orthogonally adjacent entries are distinct.

Offset 0, canonical program `A396257.P15936634037170540528`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396257 (n : ℕ) : ℤ :=
  A396257.P15936634037170540528.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396257.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396280.P17934408137888544168

`ogf((2+12x^2+40x^3+82x^4-56x^5+16x^6)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A396280.P17934408137888544168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, 12, 40, 82, -56, 16] [1, -4, 6, -4, 1] n

end

end A396280.P17934408137888544168

noncomputable section

/-- A396280: a(1) = 2, a(2) = 8, a(3) = 32; a(n) = 16*(n-2)^3 for n >= 4.

Offset 1, canonical program `A396280.P17934408137888544168`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396280 (n : ℕ) : ℤ :=
  A396280.P17934408137888544168.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396280.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396285.P15227864129736478013

`1/3*(C((n+1)², 3)+2*floor((n+1)²/3))`
-/

namespace A396285.P15227864129736478013
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * ((Nat.choose ((n + 1) ^ 2) 3 : ℤ) + 2 * ⌊((n + 1) ^ 2 : ℚ) / 3⌋ : ℚ)

end

end A396285.P15227864129736478013

noncomputable section

/-- A396285: a(n) is the number of distinct triples of triangles chosen from the n^2 unit triangles of the triangular grid up to rotation.

Offset 1, canonical program `A396285.P15227864129736478013`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396285 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396285.P15227864129736478013.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396285.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396288.P9785100004130404729

`n*(12*n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396288.P9785100004130404729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((12 * n : ℤ) - 1)

end

end A396288.P9785100004130404729

noncomputable section

/-- A396288: a(n) = n*(12*n-1).

Offset 0, canonical program `A396288.P9785100004130404729`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n-1)` (program `A396288.P9785100004130404729`, by `A396288.P9785100004130404729.correct`). Lean does not check the parsing of the name. -/
def A396288 (n : ℕ) : ℤ :=
  A396288.P9785100004130404729.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n-1)` (program `A396288.P9785100004130404729`, by `A396288.P9785100004130404729.correct`). Lean does not check the parsing of the name. -/
def A396288.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396289.P3873563288867245151

`n*(12*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396289.P3873563288867245151
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (12 * n + 1)

end

end A396289.P3873563288867245151

noncomputable section

/-- A396289: a(n) = n*(12*n+1).

Offset 0, canonical program `A396289.P3873563288867245151`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n+1)` (program `A396289.P3873563288867245151`, by `A396289.P3873563288867245151.correct`). Lean does not check the parsing of the name. -/
def A396289 (n : ℕ) : ℤ :=
  (A396289.P3873563288867245151.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n+1)` (program `A396289.P3873563288867245151`, by `A396289.P3873563288867245151.correct`). Lean does not check the parsing of the name. -/
def A396289.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396290.P13947745858028629092

`n*(12*n+5)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396290.P13947745858028629092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (12 * n + 5)

end

end A396290.P13947745858028629092

noncomputable section

/-- A396290: a(n) = n*(12*n+5).

Offset 0, canonical program `A396290.P13947745858028629092`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n+5)` (program `A396290.P13947745858028629092`, by `A396290.P13947745858028629092.correct`). Lean does not check the parsing of the name. -/
def A396290 (n : ℕ) : ℤ :=
  (A396290.P13947745858028629092.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n+5)` (program `A396290.P13947745858028629092`, by `A396290.P13947745858028629092.correct`). Lean does not check the parsing of the name. -/
def A396290.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396291.P2280103338649089632

`n*(12*n-5)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396291.P2280103338649089632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((12 * n : ℤ) - 5)

end

end A396291.P2280103338649089632

noncomputable section

/-- A396291: a(n) = n*(12*n-5).

Offset 0, canonical program `A396291.P2280103338649089632`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n-5)` (program `A396291.P2280103338649089632`, by `A396291.P2280103338649089632.correct`). Lean does not check the parsing of the name. -/
def A396291 (n : ℕ) : ℤ :=
  A396291.P2280103338649089632.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(12*n-5)` (program `A396291.P2280103338649089632`, by `A396291.P2280103338649089632.correct`). Lean does not check the parsing of the name. -/
def A396291.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396310.P15637081066417192461

`(8-7*n)²*n*(25*n-24)`
-/

namespace A396310.P15637081066417192461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 - (7 * n : ℤ)) ^ 2 * (n : ℤ) * ((25 * n : ℤ) - 24)

end

end A396310.P15637081066417192461

noncomputable section

/-- A396310: a(n)/9! is the coefficient of x^9 in the Taylor expansion of the k-th iteration of sin(x).

Offset 0, canonical program `A396310.P15637081066417192461`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396310 (n : ℕ) : ℤ :=
  A396310.P15637081066417192461.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396310.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396311.P12780869091172628652

`a(n-1)+3*a(n-3)+a(n-4)+3*a(n-5)+a(n-7)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4, a(4)=8, a(5)=15, a(6)=31`
-/

namespace A396311.P12780869091172628652
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 4, 8, 15, 31] fun n a =>
  a (n - 1) + 3 * a (n - 3) + a (n - 4) + 3 * a (n - 5) + a (n - 7)

end

end A396311.P12780869091172628652

noncomputable section

/-- A396311: Number of tilings of a 5 X n rectangle by unit squares and the Ferrers tile (3,2,1).

Offset 0, canonical program `A396311.P12780869091172628652`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396311 (n : ℕ) : ℤ :=
  (A396311.P12780869091172628652.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396311.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396312.P10265567404779375665

`ogf(1/(1-x-4x^4-3x^5-3x^6-6x^7-2x^8-2x^9-4x^10-x^13))`
-/

namespace A396312.P10265567404779375665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 0, 0, -4, -3, -3, -6, -2, -2, -4, 0, 0, -1] n

end

end A396312.P10265567404779375665

noncomputable section

/-- A396312: Number of tilings of an (h+3) X n rectangle by unit squares and the Ferrers tile (h,2,2,1), for h >= 4.

Offset 0, canonical program `A396312.P10265567404779375665`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396312 (n : ℕ) : ℤ :=
  A396312.P10265567404779375665.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396312.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396313.P9142973888799398951

`a(n-1)+3*a(n-3)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=4, a(4)=7`
-/

namespace A396313.P9142973888799398951
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 4, 7] fun n a =>
  a (n - 1) + 3 * a (n - 3) + a (n - 5)

end

end A396313.P9142973888799398951

noncomputable section

/-- A396313: Number of tilings of a 5 X n rectangle by unit squares and the Ferrers tile (3,3,2).

Offset 0, canonical program `A396313.P9142973888799398951`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396313 (n : ℕ) : ℤ :=
  (A396313.P9142973888799398951.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396313.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396317.P8377799462079475610

`90*C(n, 4)²+36*C(n, 4)*C(n, 3)+2*C(n, 2)*C(n, 4)`
-/

namespace A396317.P8377799462079475610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  90 * Nat.choose n 4 ^ 2 + 36 * Nat.choose n 4 * Nat.choose n 3 + 2 * Nat.choose n 2 * Nat.choose n 4

end

end A396317.P8377799462079475610

noncomputable section

/-- A396317: Number of n X n binary matrices with exactly 8 1's such that there are an even number of 1's in every row and column.

Offset 0, canonical program `A396317.P8377799462079475610`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396317 (n : ℕ) : ℤ :=
  (A396317.P8377799462079475610.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396317.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396321.P1360173914200064195

`(n-2)*(n-1)²*n²*(n+1)²*((n+1)*((n+1)*(17*(n+1)-127)+300)-236)/120`
-/

namespace A396321.P1360173914200064195
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 2) * ((n : ℤ) - 1) ^ 2 * (n ^ 2 : ℤ) * ((n + 1) ^ 2 : ℤ) * ((n + 1 : ℤ) * ((n + 1 : ℤ) * ((17 * (n + 1) : ℤ) - 127) + 300) - 236) : ℚ) / 120

end

end A396321.P1360173914200064195

noncomputable section

/-- A396321: Number of n X n binary matrices with exactly 10 1's such that there are an even number of 1's in every row and column.

Offset 1, canonical program `A396321.P1360173914200064195`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396321 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396321.P1360173914200064195.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396321.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396322.P11753024341592081400

`ogf((10x^5-20x^6+6x^7)/(1-8x+22x^2-20x^3-11x^4+28x^5-12x^6))`
-/

namespace A396322.P11753024341592081400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 10, -20, 6] [1, -8, 22, -20, -11, 28, -12] n

end

end A396322.P11753024341592081400

noncomputable section

/-- A396322: Expansion of e.g.f. exp(x)*(cosh(x)-1)*(sinh(x)-x).

Offset 0, canonical program `A396322.P11753024341592081400`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396322 (n : ℕ) : ℤ :=
  A396322.P11753024341592081400.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396322.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396344.P15016918885993711818

`ogf((3+4x-7x^2-6x^3-x^4-4x^5+3x^6+2x^7)/(1-4x^2+2x^4+2x^6-x^8))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396344.P15016918885993711818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4, -7, -6, -1, -4, 3, 2] [1, 0, -4, 0, 2, 0, 2, 0, -1] n

end

end A396344.P15016918885993711818

noncomputable section

/-- A396344: Expansion of x * (3+4*x-7*x^2-6*x^3-x^4-4*x^5+3*x^6+2*x^7)/((1-x) * (1+x) * (1-3*x^2-x^4+x^6)).

Offset 1, canonical program `A396344.P15016918885993711818`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+4x-7x^2-6x^3-x^4-4x^5+3x^6+2x^7)/(1-4x^2+2x^4+2x^6-x^8))` (program `A396344.P15016918885993711818`, by `A396344.P15016918885993711818.correct`). Lean does not check the parsing of the name. -/
def A396344 (n : ℕ) : ℤ :=
  A396344.P15016918885993711818.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+4x-7x^2-6x^3-x^4-4x^5+3x^6+2x^7)/(1-4x^2+2x^4+2x^6-x^8))` (program `A396344.P15016918885993711818`, by `A396344.P15016918885993711818.correct`). Lean does not check the parsing of the name. -/
def A396344.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396345.P1990905254869130227

`ogf((3+3x-8x^2-3x^3+2x^4-3x^5+4x^6+x^7-x^8)/(1-x-4x^2+4x^3+2x^4-2x^5+2x^6-2x^7-x^8+x^9))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396345.P1990905254869130227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 3, -8, -3, 2, -3, 4, 1, -1] [1, -1, -4, 4, 2, -2, 2, -2, -1, 1] n

end

end A396345.P1990905254869130227

noncomputable section

/-- A396345: Expansion of x * (3+3*x-8*x^2-3*x^3+2*x^4-3*x^5+4*x^6+x^7-x^8)/((1-x)^2 * (1+x) * (1-3*x^2-x^4+x^6)).

Offset 1, canonical program `A396345.P1990905254869130227`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+3x-8x^2-3x^3+2x^4-3x^5+4x^6+x^7-x^8)/(1-x-4x^2+4x^3+2x^4-2x^5+2x^6-2x^7-x^8+x^9))` (program `A396345.P1990905254869130227`, by `A396345.P1990905254869130227.correct`). Lean does not check the parsing of the name. -/
def A396345 (n : ℕ) : ℤ :=
  A396345.P1990905254869130227.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((3+3x-8x^2-3x^3+2x^4-3x^5+4x^6+x^7-x^8)/(1-x-4x^2+4x^3+2x^4-2x^5+2x^6-2x^7-x^8+x^9))` (program `A396345.P1990905254869130227`, by `A396345.P1990905254869130227.correct`). Lean does not check the parsing of the name. -/
def A396345.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396353.P7448405676561385034

`ogf((4+44x-40x^2+24x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A396353.P7448405676561385034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 44, -40, 24] [1, -5, 10, -10, 5, -1] n

end

end A396353.P7448405676561385034

noncomputable section

/-- A396353: Number of unsatisfiable 3-SAT formulas with n variables and 3 clauses in the multiset clause model.

Offset 1, canonical program `A396353.P7448405676561385034`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396353 (n : ℕ) : ℤ :=
  A396353.P7448405676561385034.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396353.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396403.P11039031012012612074

`col(n)^((row(n)-col(n))*(row(n)-col(n)-1)/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396403.P11039031012012612074
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℝ) ^ ((((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - 1) : ℚ) / 2 : ℝ)

end

end A396403.P11039031012012612074

noncomputable section

/-- A396403: Array read by ascending antidiagonals: A(n,k) = k^(n*(n - 1)/2) for k >= 0.

Offset 0, canonical program `A396403.P11039031012012612074`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396403 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396403.P11039031012012612074.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396403.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396473.P6846612393426705265

`ogf((1-4x^2)/(1-2x-4x^2+2x^3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396473.P6846612393426705265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -4] [1, -2, -4, 2] n

end

end A396473.P6846612393426705265

noncomputable section

/-- A396473: Expansion of g.f. (1 - 4*x^2)/(1 - 2*x - 4*x^2 + 2*x^3).

Offset 0, canonical program `A396473.P6846612393426705265`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x^2)/(1-2x-4x^2+2x^3))` (program `A396473.P6846612393426705265`, by `A396473.P6846612393426705265.correct`). Lean does not check the parsing of the name. -/
def A396473 (n : ℕ) : ℤ :=
  A396473.P6846612393426705265.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x^2)/(1-2x-4x^2+2x^3))` (program `A396473.P6846612393426705265`, by `A396473.P6846612393426705265.correct`). Lean does not check the parsing of the name. -/
def A396473.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396474.P2294582637050824259

`ogf((1-7x^2-2x^4)/(1-2x-7x^2-2x^4+2x^5))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396474.P2294582637050824259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -7, 0, -2] [1, -2, -7, 0, -2, 2] n

end

end A396474.P2294582637050824259

noncomputable section

/-- A396474: Expansion of g.f. (1 - 7*x^2 - 2*x^4)/(1 - 2*x - 7*x^2 - 2*x^4 + 2*x^5).

Offset 0, canonical program `A396474.P2294582637050824259`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-7x^2-2x^4)/(1-2x-7x^2-2x^4+2x^5))` (program `A396474.P2294582637050824259`, by `A396474.P2294582637050824259.correct`). Lean does not check the parsing of the name. -/
def A396474 (n : ℕ) : ℤ :=
  A396474.P2294582637050824259.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-7x^2-2x^4)/(1-2x-7x^2-2x^4+2x^5))` (program `A396474.P2294582637050824259`, by `A396474.P2294582637050824259.correct`). Lean does not check the parsing of the name. -/
def A396474.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396475.P16693309358590420851

`ogf((1-11x^2-20x^4)/(1-2x-11x^2-8x^3-20x^4+10x^5))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396475.P16693309358590420851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -11, 0, -20] [1, -2, -11, -8, -20, 10] n

end

end A396475.P16693309358590420851

noncomputable section

/-- A396475: Expansion of g.f. (1 - 11*x^2 - 20*x^4)/(1 - 2*x - 11*x^2 - 8*x^3 - 20*x^4 + 10*x^5).

Offset 0, canonical program `A396475.P16693309358590420851`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-11x^2-20x^4)/(1-2x-11x^2-8x^3-20x^4+10x^5))` (program `A396475.P16693309358590420851`, by `A396475.P16693309358590420851.correct`). Lean does not check the parsing of the name. -/
def A396475 (n : ℕ) : ℤ :=
  A396475.P16693309358590420851.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-11x^2-20x^4)/(1-2x-11x^2-8x^3-20x^4+10x^5))` (program `A396475.P16693309358590420851`, by `A396475.P16693309358590420851.correct`). Lean does not check the parsing of the name. -/
def A396475.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396509.P9110258302490296449

`2*(4*n+2)^(n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396509.P9110258302490296449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * (4 * n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A396509.P9110258302490296449

noncomputable section

/-- A396509: a(n) = 2 * (4*n+2)^(n-1).

Offset 0, canonical program `A396509.P9110258302490296449`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A396509.anchor (n : ℕ) : (A396509 n : ℚ) = 2 * (4 * n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A396.A396509`. -/
def A396509 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396509.P9110258302490296449.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A396509.anchor (n : ℕ) : (A396509 n : ℚ) = 2 * (4 * n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A396.A396509`. -/
def A396509.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396516.P16118586046832880944

`ogf((1-17x^2-88x^4-4x^6)/(1-2x-17x^2-28x^3-88x^4+26x^5-4x^6+4x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396516.P16118586046832880944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -17, 0, -88, 0, -4] [1, -2, -17, -28, -88, 26, -4, 4] n

end

end A396516.P16118586046832880944

noncomputable section

/-- A396516: Expansion of g.f. (1 - 17*x^2 - 88*x^4 - 4*x^6)/(1 - 2*x - 17*x^2 - 28*x^3 - 88*x^4 + 26*x^5 - 4*x^6 + 4*x^7).

Offset 0, canonical program `A396516.P16118586046832880944`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-17x^2-88x^4-4x^6)/(1-2x-17x^2-28x^3-88x^4+26x^5-4x^6+4x^7))` (program `A396516.P16118586046832880944`, by `A396516.P16118586046832880944.correct`). Lean does not check the parsing of the name. -/
def A396516 (n : ℕ) : ℤ :=
  A396516.P16118586046832880944.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-17x^2-88x^4-4x^6)/(1-2x-17x^2-28x^3-88x^4+26x^5-4x^6+4x^7))` (program `A396516.P16118586046832880944`, by `A396516.P16118586046832880944.correct`). Lean does not check the parsing of the name. -/
def A396516.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396530.P3366522132557851823

`∑{#}[2*n, (-1)^#*C(2*n, #)*C(2*(n+#), n+#)]`
-/

namespace A396530.P3366522132557851823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (2 * n) k : ℤ) * (Nat.choose (2 * (n + k)) (n + k) : ℤ)

end

end A396530.P3366522132557851823

noncomputable section

/-- A396530: First column of the triangular array with T(0, m) = binomial(2*m, m) and T(n, m) = T(n - 1, m + 3) - 2*T(n - 1, m + 2) + T(n - 1, m + 1).

Offset 0, canonical program `A396530.P3366522132557851823`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396530 (n : ℕ) : ℤ :=
  A396530.P3366522132557851823.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396530.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396532.P14538523442861767212

`∑{#}[n, (-1)^(n-#)*C(n, #)*C(2*(2*n+#), 2*n+#)]`
-/

namespace A396532.P14538523442861767212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (Nat.choose (2 * (2 * n + k)) (2 * n + k) : ℚ)

end

end A396532.P14538523442861767212

noncomputable section

/-- A396532: First column of the triangular array with T(0, m) = binomial(2*m, m) and T(n, m) = T(n - 1, m + 3) - T(n - 1, m + 2).

Offset 0, canonical program `A396532.P14538523442861767212`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396532 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396532.P14538523442861767212.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396532.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396569.P3375430248005412269

`3*a(n-1)+4*a(n-2)+2*a(n-3)` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A396569.P3375430248005412269
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  3 * a (n - 1) + 4 * a (n - 2) + 2 * a (n - 3)

end

end A396569.P3375430248005412269

noncomputable section

/-- A396569: Number of ways to tile a rectangular strip of length n, ending in a triangle, with three types of tiles.

Offset 0, canonical program `A396569.P3375430248005412269`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396569 (n : ℕ) : ℤ :=
  (A396569.P3375430248005412269.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396569.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396582.P14642037863999829688

`4*a(n-2)-2*a(n-1)` with `a(0)=1, a(1)=6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396582.P14642037863999829688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  4 * a (n - 2) - 2 * a (n - 1)

end

end A396582.P14642037863999829688

noncomputable section

/-- A396582: a(n) = 4*a(n - 2) - 2*a(n - 1) for n >= 2, a(0) = 1, a(1) = 6.

Offset 0, canonical program `A396582.P14642037863999829688`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-2)-2*a(n-1)` (program `A396582.P14642037863999829688`, by `A396582.P14642037863999829688.correct`). Lean does not check the parsing of the name. -/
def A396582 (n : ℕ) : ℤ :=
  A396582.P14642037863999829688.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-2)-2*a(n-1)` (program `A396582.P14642037863999829688`, by `A396582.P14642037863999829688.correct`). Lean does not check the parsing of the name. -/
def A396582.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396584.P5182168981487178385

`(4-3*(-1)^n)*5^floor(n/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396584.P5182168981487178385
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 - 3 * (-1) ^ n : ℚ) * (5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A396584.P5182168981487178385

noncomputable section

/-- A396584: a(n) = (4 - 3*(-1)^n) * 5^floor(n/2).

Offset 0, canonical program `A396584.P5182168981487178385`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A396584.anchor (n : ℕ) : (A396584 n : ℚ) = (4 - 3 * (-1) ^ n : ℚ) * (5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)` in `Proof.A396.A396584`. -/
def A396584 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396584.P5182168981487178385.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A396584.anchor (n : ℕ) : (A396584 n : ℚ) = (4 - 3 * (-1) ^ n : ℚ) * (5 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)` in `Proof.A396.A396584`. -/
def A396584.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396637.P12568346666122777158

`ogf((1-x^3-2x^4)/(1-4x+4x^2+x^3-2x^4))`
-/

namespace A396637.P12568346666122777158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1, -2] [1, -4, 4, 1, -2] n

end

end A396637.P12568346666122777158

noncomputable section

/-- A396637: Number of elements of geodesic length n in the braid group B_3.

Offset 0, canonical program `A396637.P12568346666122777158`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396637 (n : ℕ) : ℤ :=
  A396637.P12568346666122777158.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396637.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396638.P12202203418892401005

`ogf((1+x+3x^3+x^4)/(1-3x+3x^3+x^4))`
-/

namespace A396638.P12202203418892401005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 0, 3, 1] [1, -3, 0, 3, 1] n

end

end A396638.P12202203418892401005

noncomputable section

/-- A396638: Number of geodesics of length n in the braid group B_3.

Offset 0, canonical program `A396638.P12202203418892401005`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396638 (n : ℕ) : ℤ :=
  A396638.P12202203418892401005.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396638.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396650.P9443849839984249798

`T(n-2,k)-T(n-1,k-1)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A396650.P9443849839984249798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3] fun n a =>
  SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUpLeft a n

end

end A396650.P9443849839984249798

noncomputable section

/-- A396650: Triangle read by rows: the coefficients of the polynomials P(n, x) = -x * P(n-1, x) + P(n-2, x), where P(0, x) = 1 and P(1, x) = 3*x, ordered by ascending powers.

Offset 0, canonical program `A396650.P9443849839984249798`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396650 (n : ℕ) : ℤ :=
  A396650.P9443849839984249798.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396650.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396651.P1106920181312554847

`T(n-1,k-1)+T(n-2,k)` with `a(0)=1, a(1)=0, a(2)=4`
-/

namespace A396651.P1106920181312554847
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 4] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n

end

end A396651.P1106920181312554847

noncomputable section

/-- A396651: Triangle read by rows: the coefficients of the polynomials P(n, x) = x * P(n-1, x) + P(n-2, x), where P(0, x) = 1 and P(1, x) = 4*x, ordered by ascending powers.

Offset 0, canonical program `A396651.P1106920181312554847`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396651 (n : ℕ) : ℤ :=
  (A396651.P1106920181312554847.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396651.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396652.P16126139125024960913

`(2*n-3-(-1)^n)*(6*n+1-(-1)^n)/8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396652.P16126139125024960913
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * n : ℤ) - 3 - (-1) ^ n) * ((6 * n + 1 : ℤ) - (-1) ^ n) : ℚ) / 8

end

end A396652.P16126139125024960913

noncomputable section

/-- A396652: a(n) = (2*n-3-(-1)^n)*(6*n+1-(-1)^n)/8.

Offset 0, canonical program `A396652.P16126139125024960913`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A396652.anchor (n : ℕ) : (A396652 n : ℚ) = (((2 * n : ℤ) - 3 - (-1) ^ n) * ((6 * n + 1 : ℤ) - (-1) ^ n) : ℚ) / 8` in `Proof.A396.A396652`. -/
def A396652 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396652.P16126139125024960913.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A396652.anchor (n : ℕ) : (A396652 n : ℚ) = (((2 * n : ℤ) - 3 - (-1) ^ n) * ((6 * n + 1 : ℤ) - (-1) ^ n) : ℚ) / 8` in `Proof.A396.A396652`. -/
def A396652.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396691.P5579847914221138822

`∑{#}[n, C(4*n+2*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396691.P5579847914221138822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (4 * n + 2 * k) k

end

end A396691.P5579847914221138822

noncomputable section

/-- A396691: a(n) = Sum_{k=0..n} binomial(4*n+2*k,k).

Offset 0, canonical program `A396691.P5579847914221138822`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(4*n+2*#, #)]` (program `A396691.P5579847914221138822`, by `A396691.P5579847914221138822.correct`). Lean does not check the parsing of the name. -/
def A396691 (n : ℕ) : ℤ :=
  (A396691.P5579847914221138822.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(4*n+2*#, #)]` (program `A396691.P5579847914221138822`, by `A396691.P5579847914221138822.correct`). Lean does not check the parsing of the name. -/
def A396691.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396699.P6815226784310775407

`ogf((1+2x^3-2x^5+x^6)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`
-/

namespace A396699.P6815226784310775407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 2, 0, -2, 1] [1, -2, -1, 4, -1, -2, 1] n

end

end A396699.P6815226784310775407

noncomputable section

/-- A396699: a(2) = 1; a(2*m) = m*(2*m^2+1)/3 - 1 for m >= 2, and a(2*m+1) = m*(m+1)*(2*m+1)/3 for m >= 1.

Offset 2, canonical program `A396699.P6815226784310775407`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396699 (n : ℕ) : ℤ :=
  A396699.P6815226784310775407.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396699.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396709.P12936188025034876792

`ogf((2+12x^2+40x^3+82x^4-56x^5+16x^6)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A396709.P12936188025034876792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, 12, 40, 82, -56, 16] [1, -5, 10, -10, 5, -1] n

end

end A396709.P12936188025034876792

noncomputable section

/-- A396709: Partial sums of A396280.

Offset 1, canonical program `A396709.P12936188025034876792`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396709 (n : ℕ) : ℤ :=
  A396709.P12936188025034876792.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396709.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396714.P3439004166036263330

`∑[∑[floor(a(n-3))]]` with `a(0)=1, a(1)=0, a(2)=7, a(3)=7, a(4)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A396714.P3439004166036263330
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 7, 7, 4] fun n f2 =>
  f2 (n - 3)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A396714.P3439004166036263330

noncomputable section

/-- A396714: Maximum number of regions that can be formed in the plane by drawing n lollipop (or qoppa) shapes of equal radii.

Offset 0, canonical program `A396714.P3439004166036263330`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396714 (n : ℕ) : ℤ :=
  (A396714.P3439004166036263330.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A396714.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A396719.P6841675778921449716

`ogf((1-3x-66x^2-58x^3+5x^4+x^5)/(1-17x+30x^2+162x^3-59x^4-5x^5))`
-/

namespace A396719.P6841675778921449716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -66, -58, 5, 1] [1, -17, 30, 162, -59, -5] n

end

end A396719.P6841675778921449716

noncomputable section

/-- A396719: Volume (in unit cubes) of the level-n additive cube fractal in which a central cube of side 2*Pell(n-1) is surrounded by six copies of the previous level (silver-ratio scaling).

Offset 1, canonical program `A396719.P6841675778921449716`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396719 (n : ℕ) : ℤ :=
  A396719.P6841675778921449716.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396719.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396752.P6457167168212834435

`n*floor(sqrt(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396752.P6457167168212834435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * Nat.sqrt n

end

end A396752.P6457167168212834435

noncomputable section

/-- A396752: a(n) = n * floor(sqrt(n)).

Offset 0, canonical program `A396752.P6457167168212834435`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*floor(sqrt(n))` (program `A396752.P6457167168212834435`, by `A396752.P6457167168212834435.correct`). Lean does not check the parsing of the name. -/
def A396752 (n : ℕ) : ℤ :=
  (A396752.P6457167168212834435.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*floor(sqrt(n))` (program `A396752.P6457167168212834435`, by `A396752.P6457167168212834435.correct`). Lean does not check the parsing of the name. -/
def A396752.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396772.P17158471524454405549

`ogf((-x+4x^2-3x^3+x^4)/(1-3x+4x^2-3x^3+x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396772.P17158471524454405549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, -1, 4, -3, 1] [1, -3, 4, -3, 1] n

end

end A396772.P17158471524454405549

noncomputable section

/-- A396772: Expansion of x*(-1 + 4*x - 3*x^2 + x^3)/((1 - x)^2 * (1 - x + x^2)).

Offset 0, canonical program `A396772.P17158471524454405549`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-x+4x^2-3x^3+x^4)/(1-3x+4x^2-3x^3+x^4))` (program `A396772.P17158471524454405549`, by `A396772.P17158471524454405549.correct`). Lean does not check the parsing of the name. -/
def A396772 (n : ℕ) : ℤ :=
  A396772.P17158471524454405549.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((-x+4x^2-3x^3+x^4)/(1-3x+4x^2-3x^3+x^4))` (program `A396772.P17158471524454405549`, by `A396772.P17158471524454405549.correct`). Lean does not check the parsing of the name. -/
def A396772.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396811.P3599046288112504341

`ogf((x^2+2x^3+2x^4+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`
-/

namespace A396811.P3599046288112504341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 2, 2, 0, 1] [1, -1, -1, 1, -1, 1, 1, -1] n

end

end A396811.P3599046288112504341

noncomputable section

/-- A396811: Lower (1,1/2) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A396811.P3599046288112504341`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396811 (n : ℕ) : ℤ :=
  A396811.P3599046288112504341.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396811.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396812.P15073648604974252272

`ogf((x+x^2+2x^4+x^5+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`
-/

namespace A396812.P15073648604974252272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 0, 2, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] n

end

end A396812.P15073648604974252272

noncomputable section

/-- A396812: Upper (1,1/2) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A396812.P15073648604974252272`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396812 (n : ℕ) : ℤ :=
  A396812.P15073648604974252272.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396812.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396813.P17724190331950591389

`ogf((x+2x^3+2x^4+x^5)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`
-/

namespace A396813.P17724190331950591389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 2, 2, 1] [1, -1, -1, 1, -1, 1, 1, -1] n

end

end A396813.P17724190331950591389

noncomputable section

/-- A396813: Lower (1/2,1) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A396813.P17724190331950591389`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396813 (n : ℕ) : ℤ :=
  A396813.P17724190331950591389.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396813.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396814.P11618353801760511473

`ogf((x+x^2+2x^3+x^5+x^6)/(1-x-x^2+x^3-x^4+x^5+x^6-x^7))`
-/

namespace A396814.P11618353801760511473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, 0, 1, 1] [1, -1, -1, 1, -1, 1, 1, -1] n

end

end A396814.P11618353801760511473

noncomputable section

/-- A396814: Upper (1/2,1) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A396814.P11618353801760511473`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396814 (n : ℕ) : ℤ :=
  A396814.P11618353801760511473.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396814.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396831.P9098142302927561969

`floor(10^(n+1)*(log(n+1)-floor(log(n+1))))%10`
-/

namespace A396831.P9098142302927561969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(10 ^ (n + 1) : ℝ) * (Real.log (n + 1 : ℝ) - (⌊Real.log (n + 1 : ℝ)⌋ : ℝ))⌋ 10

end

end A396831.P9098142302927561969

noncomputable section

/-- A396831: a(n) is the n-th digit after the decimal point in the decimal expansion of the natural logarithm of n.

Offset 1, canonical program `A396831.P9098142302927561969`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396831 (n : ℕ) : ℤ :=
  A396831.P9098142302927561969.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396831.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396833.P2013370594333434394

`∑{#}[floor(n/2), C(n, #)*C(2*#, #)*C(#, n-2*#)]`
-/

namespace A396833.P2013370594333434394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose n k * Nat.choose (2 * k) k * Nat.choose k ((n : ℤ) - (2 * k : ℤ)).toNat

end

end A396833.P2013370594333434394

noncomputable section

/-- A396833: The constant coefficient of (x + y + y^-1 + x^-1 + x^-1*y^-1)^n.

Offset 0, canonical program `A396833.P2013370594333434394`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396833 (n : ℕ) : ℤ :=
  (A396833.P2013370594333434394.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396833.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396834.P5378204169958425296

`ogf((x^2+x^3+x^4+2x^6+x^7)/(1-x-x^2+x^3-x^6+x^7+x^8-x^9))`
-/

namespace A396834.P5378204169958425296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 1, 1, 0, 2, 1] [1, -1, -1, 1, 0, 0, -1, 1, 1, -1] n

end

end A396834.P5378204169958425296

noncomputable section

/-- A396834: Lower (2/3,1/3) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A396834.P5378204169958425296`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396834 (n : ℕ) : ℤ :=
  A396834.P5378204169958425296.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396834.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396835.P7164218109678521147

`floor((6*n²-2*n+15+(-1)^n*(2*n-7))/24)`
-/

namespace A396835.P7164218109678521147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((6 * n ^ 2 : ℤ) - (2 * n : ℤ) + 15 + (-1) ^ n * ((2 * n : ℤ) - 7) : ℚ) / 24⌋

end

end A396835.P7164218109678521147

noncomputable section

/-- A396835: Upper (2/3,1/3) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A396835.P7164218109678521147`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396835 (n : ℕ) : ℤ :=
  A396835.P7164218109678521147.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396835.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396858.P7139502328343253310

`(n^12+3*n^8+8*n²+8*n^4+4*n^6)/24`
-/

namespace A396858.P7139502328343253310
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 12 + 3 * n ^ 8 + 8 * n ^ 2 + 8 * n ^ 4 + 4 * n ^ 6 : ℚ) / 24

end

end A396858.P7139502328343253310

noncomputable section

/-- A396858: The number of n-colorings of the faces of the pyritohedron up to rotation and reflection.

Offset 0, canonical program `A396858.P7139502328343253310`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396858 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396858.P7139502328343253310.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396858.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396870.P11015378271159518528

`4*3^(2*n+1)-floor(2*3^(n+1/2))²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396870.P11015378271159518528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * 3 ^ (2 * n + 1) : ℤ) - ⌊2 * (3 : ℝ) ^ ((n : ℚ) + (1 : ℚ) / 2 : ℝ)⌋ ^ 2

end

end A396870.P11015378271159518528

noncomputable section

/-- A396870: a(n) = 4*3^(2*n+1) - floor(2*3^(n+1/2))^2.

Offset 0, canonical program `A396870.P11015378271159518528`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*3^(2*n+1)-floor(2*3^(n+1/2))²` (program `A396870.P11015378271159518528`, by `A396870.P11015378271159518528.correct`). Lean does not check the parsing of the name. -/
def A396870 (n : ℕ) : ℤ :=
  A396870.P11015378271159518528.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*3^(2*n+1)-floor(2*3^(n+1/2))²` (program `A396870.P11015378271159518528`, by `A396870.P11015378271159518528.correct`). Lean does not check the parsing of the name. -/
def A396870.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396871.P10312368681915669094

`4*5^(2*n+1)-floor(2*5^(n+1/2))²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396871.P10312368681915669094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * 5 ^ (2 * n + 1) : ℤ) - ⌊2 * (5 : ℝ) ^ ((n : ℚ) + (1 : ℚ) / 2 : ℝ)⌋ ^ 2

end

end A396871.P10312368681915669094

noncomputable section

/-- A396871: a(n) = 4*5^(2*n+1) - floor(2*5^(n+1/2))^2.

Offset 0, canonical program `A396871.P10312368681915669094`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*5^(2*n+1)-floor(2*5^(n+1/2))²` (program `A396871.P10312368681915669094`, by `A396871.P10312368681915669094.correct`). Lean does not check the parsing of the name. -/
def A396871 (n : ℕ) : ℤ :=
  A396871.P10312368681915669094.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*5^(2*n+1)-floor(2*5^(n+1/2))²` (program `A396871.P10312368681915669094`, by `A396871.P10312368681915669094.correct`). Lean does not check the parsing of the name. -/
def A396871.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396872.P17686248699572515404

`4*7^(2*n+1)-floor(2*7^(n+1/2))²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396872.P17686248699572515404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * 7 ^ (2 * n + 1) : ℤ) - ⌊2 * (7 : ℝ) ^ ((n : ℚ) + (1 : ℚ) / 2 : ℝ)⌋ ^ 2

end

end A396872.P17686248699572515404

noncomputable section

/-- A396872: a(n) = 4*7^(2*n+1) - floor(2*7^(n+1/2))^2.

Offset 0, canonical program `A396872.P17686248699572515404`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*7^(2*n+1)-floor(2*7^(n+1/2))²` (program `A396872.P17686248699572515404`, by `A396872.P17686248699572515404.correct`). Lean does not check the parsing of the name. -/
def A396872 (n : ℕ) : ℤ :=
  A396872.P17686248699572515404.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*7^(2*n+1)-floor(2*7^(n+1/2))²` (program `A396872.P17686248699572515404`, by `A396872.P17686248699572515404.correct`). Lean does not check the parsing of the name. -/
def A396872.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396887.P14464114701607586535

`(n-3)*a(n-1)+(n-1)*a(n-3)` with `a(0)=0, a(1)=0, a(2)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396887.P14464114701607586535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  ((n : ℤ) - 3) * a (n - 1) + ((n : ℤ) - 1) * a (n - 3)

end

end A396887.P14464114701607586535

noncomputable section

/-- A396887: a(n) = (n-3)*a(n-1) + (n-1)*a(n-3); a(0) = 0, a(1) = 0, a(2) = 1.

Offset 0, canonical program `A396887.P14464114701607586535`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-3)*a(n-1)+(n-1)*a(n-3)` (program `A396887.P14464114701607586535`, by `A396887.P14464114701607586535.correct`). Lean does not check the parsing of the name. -/
def A396887 (n : ℕ) : ℤ :=
  A396887.P14464114701607586535.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n-3)*a(n-1)+(n-1)*a(n-3)` (program `A396887.P14464114701607586535`, by `A396887.P14464114701607586535.correct`). Lean does not check the parsing of the name. -/
def A396887.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396901.P13470344737756848060

`∑{#}[n, gcd((#+1)^4, (n+1)²)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396901.P13470344737756848060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.gcd ((k + 1) ^ 4) ((n + 1) ^ 2)

end

end A396901.P13470344737756848060

noncomputable section

/-- A396901: a(n) = Sum_{k=1..n} gcd(k^4,n^2).

Offset 1, canonical program `A396901.P13470344737756848060`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^4, (n+1)²)]` (program `A396901.P13470344737756848060`, by `A396901.P13470344737756848060.correct`). Lean does not check the parsing of the name. -/
def A396901 (n : ℕ) : ℤ :=
  (A396901.P13470344737756848060.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^4, (n+1)²)]` (program `A396901.P13470344737756848060`, by `A396901.P13470344737756848060.correct`). Lean does not check the parsing of the name. -/
def A396901.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396903.P1799447587724595297

`∑{#}[n, gcd((#+1)^4, (n+1)^3)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A396903.P1799447587724595297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.gcd ((k + 1) ^ 4) ((n + 1) ^ 3)

end

end A396903.P1799447587724595297

noncomputable section

/-- A396903: a(n) = Sum_{k=1..n} gcd(k^4,n^3).

Offset 1, canonical program `A396903.P1799447587724595297`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^4, (n+1)^3)]` (program `A396903.P1799447587724595297`, by `A396903.P1799447587724595297.correct`). Lean does not check the parsing of the name. -/
def A396903 (n : ℕ) : ℤ :=
  (A396903.P1799447587724595297.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^4, (n+1)^3)]` (program `A396903.P1799447587724595297`, by `A396903.P1799447587724595297.correct`). Lean does not check the parsing of the name. -/
def A396903.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A396927.P10677914664923563345

`3*a(n-1)-a(n-2)-a(n-3)` with `a(0)=1, a(1)=6, a(2)=20, a(3)=54`
-/

namespace A396927.P10677914664923563345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 20, 54] fun n a =>
  3 * a (n - 1) - a (n - 2) - a (n - 3)

end

end A396927.P10677914664923563345

noncomputable section

/-- A396927: Number of elements of word-length n in the reflection group of a 5-dimensional orthoscheme with generic edge lengths.

Offset 0, canonical program `A396927.P10677914664923563345`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396927 (n : ℕ) : ℤ :=
  A396927.P10677914664923563345.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396927.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396953.P1454756326558987831

`4*a(n-1)-3*a(n-2)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=8, a(2)=35, a(3)=118, a(4)=353`
-/

namespace A396953.P1454756326558987831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8, 35, 118, 353] fun n a =>
  4 * a (n - 1) - 3 * a (n - 2) - 2 * a (n - 3) + a (n - 4)

end

end A396953.P1454756326558987831

noncomputable section

/-- A396953: Number of elements of word-length n in the reflection group of a seven-dimensional orthoscheme with distinct edge lengths.

Offset 0, canonical program `A396953.P1454756326558987831`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396953 (n : ℕ) : ℤ :=
  A396953.P1454756326558987831.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396953.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396954.P5032689482050111643

`(n+3)*(2*(n+1))!/((n+1)!*2^(n+1))-3*2^n*(n+1)!`
-/

namespace A396954.P5032689482050111643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3) * Nat.factorial (2 * (n + 1)) : ℚ) / (Nat.factorial (n + 1) * 2 ^ (n + 1) : ℚ) - (3 * 2 ^ n * Nat.factorial (n + 1) : ℚ)

end

end A396954.P5032689482050111643

noncomputable section

/-- A396954: Number of rooted binary time-consistent leaf-labeled galled trees with n leaves and exactly 1 gall.

Offset 1, canonical program `A396954.P5032689482050111643`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396954 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396954.P5032689482050111643.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396954.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A396987.P1592483923655048899

`n^4*(n^8+3*n²+8)/12`
-/

namespace A396987.P1592483923655048899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 4 * (n ^ 8 + 3 * n ^ 2 + 8) : ℚ) / 12

end

end A396987.P1592483923655048899

noncomputable section

/-- A396987: The number of n-colorings of the faces of the triakis tetrahedron up to rotation.

Offset 0, canonical program `A396987.P1592483923655048899`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396987 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A396987.P1592483923655048899.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A396987.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397034.P13546972561645627627

`floor((n+1)²/2-(n+1)²/log(n+2)+n+1)`
-/

namespace A397034.P13546972561645627627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((n + 1) ^ 2 : ℚ) / 2 : ℝ) - ((n + 1) ^ 2 : ℝ) / Real.log (n + 2 : ℝ) + (n + 1 : ℝ)⌋

end

end A397034.P13546972561645627627

noncomputable section

/-- A397034: a(n) = floor(A(n)), where A(n) is the area enclosed between the line y = x and the curve y = exp(x*log(n+1)/n) - 1 for 0 <= x <= n (the constant log(n+1)/n makes the curve pass through (n,n)).

Offset 1, canonical program `A397034.P13546972561645627627`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397034 (n : ℕ) : ℤ :=
  A397034.P13546972561645627627.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397034.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397048.P14017377840809456728

`T(n-1,k-1)+(row(n)+2*col(n))*T(n-1,k)+(row(n)+col(n))*(col(n)+1)*T(n-1,k+1)` with `a(0)=1`
-/

namespace A397048.P14017377840809456728
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triRow n + 2 * SequenceMachineLib.triCol n) * SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n) * (SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triUpRight a n

end

end A397048.P14017377840809456728

noncomputable section

/-- A397048: Triangle T(n, k) read by rows: T(n, k) = (Sum_{i=0..k} (-1)^i * binomial(k, i) * (n+i)^n) * (-1)^k / k! for 0 <= k <= n.

Offset 0, canonical program `A397048.P14017377840809456728`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397048 (n : ℕ) : ℤ :=
  (A397048.P14017377840809456728.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397048.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397063.P4385890334198674114

`ceil(2*π*sqrt((n+1)*(n+2)*(2*(n+1)+1)/6))`
-/

namespace A397063.P4385890334198674114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * Real.pi * Real.sqrt (((n + 1) * (n + 2) * (2 * (n + 1) + 1) : ℚ) / 6 : ℝ)⌉

end

end A397063.P4385890334198674114

noncomputable section

/-- A397063: a(n) is the smallest integer exceeding 2*Pi*sqrt(n*(n+1)*(2*n+1)/6).

Offset 1, canonical program `A397063.P4385890334198674114`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397063 (n : ℕ) : ℤ :=
  A397063.P4385890334198674114.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397063.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397086.P3988663382525735330

`(n-floor(sqrt(n))²)%2`
-/

namespace A397086.P3988663382525735330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((n : ℤ) - (Nat.sqrt n ^ 2 : ℤ)) 2

end

end A397086.P3988663382525735330

noncomputable section

/-- A397086: Partial sums of A397085.

Offset 0, canonical program `A397086.P3988663382525735330`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397086 (n : ℕ) : ℤ :=
  A397086.P3988663382525735330.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397086.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397105.P16734631379244146230

`ogf(x/(1-6x+27x^3))`
-/

namespace A397105.P16734631379244146230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -6, 0, 27] n

end

end A397105.P16734631379244146230

noncomputable section

/-- A397105: a(n) = 3^(n-1)*(Fibonacci(n+2) - 1).

Offset 0, canonical program `A397105.P16734631379244146230`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397105 (n : ℕ) : ℤ :=
  A397105.P16734631379244146230.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397105.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397107.P4166444551194803605

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=9, a(4)=12`
-/

namespace A397107.P4166444551194803605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 9, 12] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A397107.P4166444551194803605

noncomputable section

/-- A397107: Lower (1,2) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A397107.P4166444551194803605`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397107 (n : ℕ) : ℤ :=
  A397107.P4166444551194803605.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397107.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397108.P5735509425177347241

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=6, a(4)=12`
-/

namespace A397108.P5735509425177347241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 6, 12] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A397108.P5735509425177347241

noncomputable section

/-- A397108: Lower (2,1) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A397108.P5735509425177347241`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397108 (n : ℕ) : ℤ :=
  A397108.P5735509425177347241.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397108.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397109.P15019351161246294738

`floor((11*n²+8*n+11)/36-n%2*n/2-(n+2)%3*n/9)`
-/

namespace A397109.P15019351161246294738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(11 * n ^ 2 + 8 * n + 11 : ℚ) / 36 - ((n % 2 * n : ℕ) : ℚ) / 2 - (((n + 2) % 3 * n : ℕ) : ℚ) / 9⌋

end

end A397109.P15019351161246294738

noncomputable section

/-- A397109: Lower (1,1/2) midsequence of (floor[n/2]^2) and (ceiling[n/3]^2); see Comments.

Offset 0, canonical program `A397109.P15019351161246294738`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397109 (n : ℕ) : ℤ :=
  A397109.P15019351161246294738.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397109.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397113.P6223883879511154495

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=-1, a(2)=1, a(3)=-2, a(4)=4`
-/

namespace A397113.P6223883879511154495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 1, -2, 4] fun n a =>
  a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A397113.P6223883879511154495

noncomputable section

/-- A397113: Lower (2,-1) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A397113.P6223883879511154495`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397113 (n : ℕ) : ℤ :=
  A397113.P6223883879511154495.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397113.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397115.P17735952307214204756

`ogf((1+4x+x^2)/(1-4x-12x^2+14x^3+x^4))`
-/

namespace A397115.P17735952307214204756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 1] [1, -4, -12, 14, 1] n

end

end A397115.P17735952307214204756

noncomputable section

/-- A397115: Size of clusters of star triples of Family A in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A397115.P17735952307214204756`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397115 (n : ℕ) : ℤ :=
  A397115.P17735952307214204756.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397115.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397116.P3382353160413060835

`ogf((2+4x)/(1-4x-12x^2+14x^3+x^4))`
-/

namespace A397116.P3382353160413060835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 4] [1, -4, -12, 14, 1] n

end

end A397116.P3382353160413060835

noncomputable section

/-- A397116: Size of clusters of star triples of Family C in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A397116.P3382353160413060835`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397116 (n : ℕ) : ℤ :=
  A397116.P3382353160413060835.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397116.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397117.P8291693752339869472

`ogf((1+4x+6x^2+x^3)/(1-4x-12x^2+14x^3+x^4))`
-/

namespace A397117.P8291693752339869472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 6, 1] [1, -4, -12, 14, 1] n

end

end A397117.P8291693752339869472

noncomputable section

/-- A397117: Size of clusters of star triples of Family B in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A397117.P8291693752339869472`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397117 (n : ℕ) : ℤ :=
  A397117.P8291693752339869472.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397117.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397118.P13000304660534981691

`3*a(n-1)+15*a(n-2)+a(n-3)+12` with `a(0)=2, a(1)=15, a(2)=87`
-/

namespace A397118.P13000304660534981691
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 15, 87] fun n a =>
  3 * a (n - 1) + 15 * a (n - 2) + a (n - 3) + 12

end

end A397118.P13000304660534981691

noncomputable section

/-- A397118: Size of clusters of star triples of Family D in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A397118.P13000304660534981691`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397118 (n : ℕ) : ℤ :=
  (A397118.P13000304660534981691.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397118.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397119.P9974820454996830404

`3*a(n-1)+15*a(n-2)+a(n-3)+12` with `a(0)=4, a(1)=25, a(2)=147`
-/

namespace A397119.P9974820454996830404
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 25, 147] fun n a =>
  3 * a (n - 1) + 15 * a (n - 2) + a (n - 3) + 12

end

end A397119.P9974820454996830404

noncomputable section

/-- A397119: Size of clusters of star triples of Family E in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A397119.P9974820454996830404`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397119 (n : ℕ) : ℤ :=
  (A397119.P9974820454996830404.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397119.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397120.P1780921705813442705

`3*a(n-1)+15*a(n-2)+a(n-3)` with `a(0)=1, a(1)=4, a(2)=25`
-/

namespace A397120.P1780921705813442705
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 25] fun n a =>
  3 * a (n - 1) + 15 * a (n - 2) + a (n - 3)

end

end A397120.P1780921705813442705

noncomputable section

/-- A397120: Size of Type A Megastars of star triples in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A397120.P1780921705813442705`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397120 (n : ℕ) : ℤ :=
  (A397120.P1780921705813442705.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397120.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397182.P18391866545752869545

`floor((15*n²-6*n+4)/4)`
-/

namespace A397182.P18391866545752869545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((15 * n ^ 2 : ℤ) - (6 * n : ℤ) + 4 : ℚ) / 4⌋

end

end A397182.P18391866545752869545

noncomputable section

/-- A397182: a(n) = maximum number of regions the plane can be divided into by drawing n constrained long-legged A's.

Offset 0, canonical program `A397182.P18391866545752869545`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397182 (n : ℕ) : ℤ :=
  A397182.P18391866545752869545.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397182.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397233.P6743435991730158212

`ogf(1/(1-x^4-x^5-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397233.P6743435991730158212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, 0, -1, -1, 0, -1] n

end

end A397233.P6743435991730158212

noncomputable section

/-- A397233: Expansion of 1/(1 - x^4 - x^5 - x^7).

Offset 0, canonical program `A397233.P6743435991730158212`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^4-x^5-x^7))` (program `A397233.P6743435991730158212`, by `A397233.P6743435991730158212.correct`). Lean does not check the parsing of the name. -/
def A397233 (n : ℕ) : ℤ :=
  A397233.P6743435991730158212.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^4-x^5-x^7))` (program `A397233.P6743435991730158212`, by `A397233.P6743435991730158212.correct`). Lean does not check the parsing of the name. -/
def A397233.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397234.P13205330288265978584

`ogf(1/(1-x-x^2+x^3-x^5-x^6))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397234.P13205330288265978584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, 1, 0, -1, -1] n

end

end A397234.P13205330288265978584

noncomputable section

/-- A397234: Expansion of 1/(1 - x - x^2 + x^3 - x^5 - x^6).

Offset 0, canonical program `A397234.P13205330288265978584`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2+x^3-x^5-x^6))` (program `A397234.P13205330288265978584`, by `A397234.P13205330288265978584.correct`). Lean does not check the parsing of the name. -/
def A397234 (n : ℕ) : ℤ :=
  A397234.P13205330288265978584.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2+x^3-x^5-x^6))` (program `A397234.P13205330288265978584`, by `A397234.P13205330288265978584.correct`). Lean does not check the parsing of the name. -/
def A397234.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397235.P4846453791304873991

`ogf(1/(1-2x-x^2+x^3-x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397235.P4846453791304873991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, -1, 1, -1] n

end

end A397235.P4846453791304873991

noncomputable section

/-- A397235: Expansion of 1/(1 - 2*x - x^2 + x^3 - x^4).

Offset 0, canonical program `A397235.P4846453791304873991`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-x^2+x^3-x^4))` (program `A397235.P4846453791304873991`, by `A397235.P4846453791304873991.correct`). Lean does not check the parsing of the name. -/
def A397235 (n : ℕ) : ℤ :=
  A397235.P4846453791304873991.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x-x^2+x^3-x^4))` (program `A397235.P4846453791304873991`, by `A397235.P4846453791304873991.correct`). Lean does not check the parsing of the name. -/
def A397235.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397236.P4792645745444745250

`ogf(1/(1-x^3-x^4-2x^5-x^7))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397236.P4792645745444745250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, -1, -1, -2, 0, -1] n

end

end A397236.P4792645745444745250

noncomputable section

/-- A397236: Expansion of 1/(1 - x^3 - x^4 - 2*x^5 - x^7).

Offset 0, canonical program `A397236.P4792645745444745250`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^3-x^4-2x^5-x^7))` (program `A397236.P4792645745444745250`, by `A397236.P4792645745444745250.correct`). Lean does not check the parsing of the name. -/
def A397236 (n : ℕ) : ℤ :=
  A397236.P4792645745444745250.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x^3-x^4-2x^5-x^7))` (program `A397236.P4792645745444745250`, by `A397236.P4792645745444745250.correct`). Lean does not check the parsing of the name. -/
def A397236.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397237.P3136485618652841643

`ogf(1/(1-2x+x^2-x^3-2x^4-x^5))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397237.P3136485618652841643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 1, -1, -2, -1] n

end

end A397237.P3136485618652841643

noncomputable section

/-- A397237: Expansion of 1/(1 - 2*x + x^2 - x^3 - 2*x^4 - x^5).

Offset 0, canonical program `A397237.P3136485618652841643`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^3-2x^4-x^5))` (program `A397237.P3136485618652841643`, by `A397237.P3136485618652841643.correct`). Lean does not check the parsing of the name. -/
def A397237 (n : ℕ) : ℤ :=
  A397237.P3136485618652841643.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+x^2-x^3-2x^4-x^5))` (program `A397237.P3136485618652841643`, by `A397237.P3136485618652841643.correct`). Lean does not check the parsing of the name. -/
def A397237.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397266.P8259977476271773950

`ogf((x+2x^2+2x^3+5x^4+7x^5+8x^6+6x^7+3x^8)/(1+x-2x^3-3x^4-x^5+x^6+3x^7+2x^8-x^10-x^11))`
-/

namespace A397266.P8259977476271773950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 2, 5, 7, 8, 6, 3] [1, 1, 0, -2, -3, -1, 1, 3, 2, 0, -1, -1] n

end

end A397266.P8259977476271773950

noncomputable section

/-- A397266: Lower (1,1) midsequence of (floor[n/2]^2) and (ceiling[n/3]^2); see Comments.

Offset 0, canonical program `A397266.P8259977476271773950`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397266 (n : ℕ) : ℤ :=
  A397266.P8259977476271773950.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397266.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397267.P8739381625799600127

`ogf((x+3x^2+4x^3+6x^4+5x^5+4x^6+4x^7+4x^8+2x^9+x^10)/(1+x-2x^3-3x^4-x^5+x^6+3x^7+2x^8-x^10-x^11))`
-/

namespace A397267.P8739381625799600127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 4, 6, 5, 4, 4, 4, 2, 1] [1, 1, 0, -2, -3, -1, 1, 3, 2, 0, -1, -1] n

end

end A397267.P8739381625799600127

noncomputable section

/-- A397267: Upper (1/2,1) midsequence of (floor[n/2]^2) and (ceiling[n/3]^2); see Comments.

Offset 0, canonical program `A397267.P8739381625799600127`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397267 (n : ℕ) : ℤ :=
  A397267.P8739381625799600127.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397267.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397268.P810974349420799551

`ogf((2x-x^2+2x^3-x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A397268.P810974349420799551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1, 2, -1] [1, -1, -2, 2, 1, -1] n

end

end A397268.P810974349420799551

noncomputable section

/-- A397268: Lower (-1,2) midsequence of (floor[n/2]^2) and (ceiling[n/2]^2); see Comments.

Offset 0, canonical program `A397268.P810974349420799551`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397268 (n : ℕ) : ℤ :=
  A397268.P810974349420799551.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397268.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397269.P4273237033905400757

`n*(8*n²-9*n-2-(9*n-6)*(-1)^n)/48`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397269.P4273237033905400757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * ((8 * n ^ 2 : ℤ) - (9 * n : ℤ) - 2 - ((9 * n : ℤ) - 6) * (-1) ^ n) : ℚ) / 48

end

end A397269.P4273237033905400757

noncomputable section

/-- A397269: a(n) = n*(8*n^2-9*n-2-(9*n-6)*(-1)^n)/48.

Offset 0, canonical program `A397269.P4273237033905400757`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A397269.anchor (n : ℕ) : (A397269 n : ℚ) = ((n : ℤ) * ((8 * n ^ 2 : ℤ) - (9 * n : ℤ) - 2 - ((9 * n : ℤ) - 6) * (-1) ^ n) : ℚ) / 48` in `Proof.A397.A397269`. -/
def A397269 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A397269.P4273237033905400757.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A397269.anchor (n : ℕ) : (A397269 n : ℚ) = ((n : ℤ) * ((8 * n ^ 2 : ℤ) - (9 * n : ℤ) - 2 - ((9 * n : ℤ) - 6) * (-1) ^ n) : ℚ) / 48` in `Proof.A397.A397269`. -/
def A397269.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397270.P11203406880893266705

`(2*n-3-(-1)^n)*(32*n²-9*n+7*n*(-1)^n)/96`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397270.P11203406880893266705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((2 * n : ℤ) - 3 - (-1) ^ n) * ((32 * n ^ 2 : ℤ) - (9 * n : ℤ) + (7 * n : ℤ) * (-1) ^ n) : ℚ) / 96

end

end A397270.P11203406880893266705

noncomputable section

/-- A397270: a(n) = (2*n-3-(-1)^n)*(32*n^2-9*n+7*n*(-1)^n)/96.

Offset 0, canonical program `A397270.P11203406880893266705`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A397270.anchor (n : ℕ) : (A397270 n : ℚ) = (((2 * n : ℤ) - 3 - (-1) ^ n) * ((32 * n ^ 2 : ℤ) - (9 * n : ℤ) + (7 * n : ℤ) * (-1) ^ n) : ℚ) / 96` in `Proof.A397.A397270`. -/
def A397270 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A397270.P11203406880893266705.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A397270.anchor (n : ℕ) : (A397270 n : ℚ) = (((2 * n : ℤ) - 3 - (-1) ^ n) * ((32 * n ^ 2 : ℤ) - (9 * n : ℤ) + (7 * n : ℤ) * (-1) ^ n) : ℚ) / 96` in `Proof.A397.A397270`. -/
def A397270.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397302.P13928652229525492294

`3*a(n-1)+4*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=2, a(2)=10`
-/

namespace A397302.P13928652229525492294
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 10] fun n a =>
  3 * a (n - 1) + 4 * a (n - 2) + 2 * a (n - 3)

end

end A397302.P13928652229525492294

noncomputable section

/-- A397302: Number of ways to tile a strip of length n with three types of tiles.

Offset 0, canonical program `A397302.P13928652229525492294`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397302 (n : ℕ) : ℤ :=
  (A397302.P13928652229525492294.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397302.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397309.P5049960334563767598

`ogf((38-164x+114x^2-8x^3)/(1-19x+41x^2-19x^3+x^4))`
-/

namespace A397309.P5049960334563767598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [38, -164, 114, -8] [1, -19, 41, -19, 1] n

end

end A397309.P5049960334563767598

noncomputable section

/-- A397309: Number of perfect matchings of the 5 X 2n grid graph embedded on the Klein bottle.

Offset 1, canonical program `A397309.P5049960334563767598`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397309 (n : ℕ) : ℤ :=
  A397309.P5049960334563767598.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397309.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397331.P14098152171182667396

`T(n-1,k-1)+(row(n)+2*col(n)-1)*T(n-1,k)+(row(n)+col(n)-1)*(col(n)+1)*T(n-1,k+1)` with `a(0)=1`
-/

namespace A397331.P14098152171182667396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + ((SequenceMachineLib.triRow n + 2 * SequenceMachineLib.triCol n : ℤ) - 1) * SequenceMachineLib.triUp a n + ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - 1) * (SequenceMachineLib.triCol n + 1 : ℤ) * SequenceMachineLib.triUpRight a n

end

end A397331.P14098152171182667396

noncomputable section

/-- A397331: Triangle read by rows: T(n, k) = P(n, k, -1) where P(n, k, x) = (1/k!) * Sum_{j=0..k}((-1)^(k - j) * binomial(k, j) * (n + x + j)^n).

Offset 0, canonical program `A397331.P14098152171182667396`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397331 (n : ℕ) : ℤ :=
  A397331.P14098152171182667396.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397331.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397333.P1220039132598529868

`T(n-1,k-1)+(row(n)+2*col(n)+1)*T(n-1,k)+(row(n)+col(n)+1)*(col(n)+1)*T(n-1,k+1)` with `a(0)=1`
-/

namespace A397333.P1220039132598529868
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triRow n + 2 * SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triUp a n + (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triUpRight a n

end

end A397333.P1220039132598529868

noncomputable section

/-- A397333: Triangle read by rows: T(n, k) = P(n, k, 1) where P(n, k, x) = (1/k!) * Sum_{j=0..k}((-1)^(k - j) * binomial(k, j) * (n + x + j)^n).

Offset 0, canonical program `A397333.P1220039132598529868`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397333 (n : ℕ) : ℤ :=
  (A397333.P1220039132598529868.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397333.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397339.P368990297149327062

`ogf((1-x+2x^2-x^4)/(1-3x+3x^2-x^3))`
-/

namespace A397339.P368990297149327062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 2, 0, -1] [1, -3, 3, -1] n

end

end A397339.P368990297149327062

noncomputable section

/-- A397339: Number of distinct triples (i,p,f) arising from a simple graph with n edges, where i, p and f count the edges having 0, 1, and 2 endpoints of degree greater than 1, respectively.

Offset 1, canonical program `A397339.P368990297149327062`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397339 (n : ℕ) : ℤ :=
  A397339.P368990297149327062.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397339.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397371.P7818601092111456214

`n+n*floor(sqrt(n))`
-/

namespace A397371.P7818601092111456214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + n * Nat.sqrt n

end

end A397371.P7818601092111456214

noncomputable section

/-- A397371: a(n) = n times the square root of the smallest square number greater than n.

Offset 0, canonical program `A397371.P7818601092111456214`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397371 (n : ℕ) : ℤ :=
  (A397371.P7818601092111456214.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397371.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397386.P7285958036870640858

`∑{#}[n, C(n+3*#, 4*#)*C(n+4*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397386.P7285958036870640858
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 3 * k) (4 * k) * Nat.choose (n + 4 * k) k

end

end A397386.P7285958036870640858

noncomputable section

/-- A397386: a(n) = Sum_{k=0..n} binomial(n+3*k,4*k) * binomial(n+4*k,k).

Offset 0, canonical program `A397386.P7285958036870640858`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+3*#, 4*#)*C(n+4*#, #)]` (program `A397386.P7285958036870640858`, by `A397386.P7285958036870640858.correct`). Lean does not check the parsing of the name. -/
def A397386 (n : ℕ) : ℤ :=
  (A397386.P7285958036870640858.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+3*#, 4*#)*C(n+4*#, #)]` (program `A397386.P7285958036870640858`, by `A397386.P7285958036870640858.correct`). Lean does not check the parsing of the name. -/
def A397386.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397404.P13267547636590681043

`a(floor((n+1)/2)-1)+(n+1)*(n+2)/2` with `a(0)=1`
-/

namespace A397404.P13267547636590681043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (⌊(n + 1 : ℚ) / 2⌋ - 1).toNat + ((n + 1) * (n + 2) : ℚ) / 2

end

end A397404.P13267547636590681043

noncomputable section

/-- A397404: Number of inversions of the (2*n)-th Josephus permutation with step 2.

Offset 1, canonical program `A397404.P13267547636590681043`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397404 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A397404.P13267547636590681043.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397404.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397405.P10130307376618811225

`comp[ceil(2^(n-1))-(-1)^n]`
-/

namespace A397405.P10130307376618811225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ - (-1) ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A397405.P10130307376618811225

noncomputable section

/-- A397405: Numbers that are not Jacobsthal-Lucas numbers.

Offset 1, canonical program `A397405.P10130307376618811225`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397405 (n : ℕ) : ℤ :=
  (A397405.P10130307376618811225.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397405.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A397437.P2934526097843624774

`2*a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=5, a(2)=14, a(3)=33`
-/

namespace A397437.P2934526097843624774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 14, 33] fun n a =>
  2 * a (n - 1) + a (n - 2) - a (n - 3)

end

end A397437.P2934526097843624774

noncomputable section

/-- A397437: Number of elements of word-length n in the reflection group of a 4-dimensional orthoscheme with generic edge lengths.

Offset 0, canonical program `A397437.P2934526097843624774`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397437 (n : ℕ) : ℤ :=
  A397437.P2934526097843624774.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397437.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397438.P9704635539638965306

`3*a(n-1)-3*a(n-3)` with `a(0)=1, a(1)=7, a(2)=27, a(3)=82, a(4)=226`
-/

namespace A397438.P9704635539638965306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 27, 82, 226] fun n a =>
  3 * a (n - 1) - 3 * a (n - 3)

end

end A397438.P9704635539638965306

noncomputable section

/-- A397438: Number of elements of word-length n in the reflection group of a 6-dimensional orthoscheme with generic edge lengths.

Offset 0, canonical program `A397438.P9704635539638965306`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397438 (n : ℕ) : ℤ :=
  A397438.P9704635539638965306.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397438.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397439.P2030397398083014680

`2*a(n-1)` with `a(0)=1, a(1)=4, a(2)=9`
-/

namespace A397439.P2030397398083014680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 9] fun n a =>
  2 * a (n - 1)

end

end A397439.P2030397398083014680

noncomputable section

/-- A397439: Number of elements of word-length n in the reflection group of a 3-dimensional orthoscheme with generic edge lengths.

Offset 0, canonical program `A397439.P2030397398083014680`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397439 (n : ℕ) : ℤ :=
  (A397439.P2030397398083014680.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397439.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397444.P9187088293383785550

`3*n²+1-(-1)^n`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397444.P9187088293383785550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n ^ 2 + 1 : ℤ) - (-1) ^ n

end

end A397444.P9187088293383785550

noncomputable section

/-- A397444: Anion excess of a saturated rock-salt (NaCl) cube with n atoms along each edge: a(n) = 3*n^2 + 1 - (-1)^n.

Offset 0, canonical program `A397444.P9187088293383785550`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n²+1-(-1)^n` (program `A397444.P9187088293383785550`, by `A397444.P9187088293383785550.correct`). Lean does not check the parsing of the name. -/
def A397444 (n : ℕ) : ℤ :=
  A397444.P9187088293383785550.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n²+1-(-1)^n` (program `A397444.P9187088293383785550`, by `A397444.P9187088293383785550.correct`). Lean does not check the parsing of the name. -/
def A397444.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397472.P16857331926682471212

`∑{#}[n, C(2*#, #)^3*C(2*(n-#), n-#)^3]`
-/

namespace A397472.P16857331926682471212
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * k) k ^ 3 * Nat.choose (2 * ((n : ℤ) - (k : ℤ))).toNat ((n : ℤ) - (k : ℤ)).toNat ^ 3

end

end A397472.P16857331926682471212

noncomputable section

/-- A397472: a(n) = 64^n * [z^n] 2F1(1/4, 1/4; 1; z)^4.

Offset 0, canonical program `A397472.P16857331926682471212`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397472 (n : ℕ) : ℤ :=
  (A397472.P16857331926682471212.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397472.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397541.P17184798670229268133

`∑{#}[n, C(2*n+3*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397541.P17184798670229268133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n + 3 * k) k

end

end A397541.P17184798670229268133

noncomputable section

/-- A397541: a(n) = Sum_{k=0..n} binomial(2*n+3*k,k).

Offset 0, canonical program `A397541.P17184798670229268133`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+3*#, #)]` (program `A397541.P17184798670229268133`, by `A397541.P17184798670229268133.correct`). Lean does not check the parsing of the name. -/
def A397541 (n : ℕ) : ℤ :=
  (A397541.P17184798670229268133.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+3*#, #)]` (program `A397541.P17184798670229268133`, by `A397541.P17184798670229268133.correct`). Lean does not check the parsing of the name. -/
def A397541.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397560.P10315512801496396410

`a(n-1)+a(n-7)-a(n-8)` with `a(0)=0, a(1)=2, a(2)=3, a(3)=4, a(4)=5, a(5)=6, a(6)=8, a(7)=8`
-/

namespace A397560.P10315512801496396410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 3, 4, 5, 6, 8, 8] fun n a =>
  a (n - 1) + a (n - 7) - a (n - 8)

end

end A397560.P10315512801496396410

noncomputable section

/-- A397560: a(n) = ceiling(8*n/7) + [n == 6 (mod 7)].

Offset 0, canonical program `A397560.P10315512801496396410`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397560 (n : ℕ) : ℤ :=
  A397560.P10315512801496396410.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397560.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397563.P2417718872384134828

`∑{#}[n, C(3*n+3*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397563.P2417718872384134828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (3 * n + 3 * k) k

end

end A397563.P2417718872384134828

noncomputable section

/-- A397563: a(n) = Sum_{k=0..n} binomial(3*n+3*k,k).

Offset 0, canonical program `A397563.P2417718872384134828`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+3*#, #)]` (program `A397563.P2417718872384134828`, by `A397563.P2417718872384134828.correct`). Lean does not check the parsing of the name. -/
def A397563 (n : ℕ) : ℤ :=
  (A397563.P2417718872384134828.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+3*#, #)]` (program `A397563.P2417718872384134828`, by `A397563.P2417718872384134828.correct`). Lean does not check the parsing of the name. -/
def A397563.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397564.P1344736836338881572

`∑{#}[n, C(2*n+4*#, #)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397564.P1344736836338881572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * n + 4 * k) k

end

end A397564.P1344736836338881572

noncomputable section

/-- A397564: a(n) = Sum_{k=0..n} binomial(2*n+4*k,k).

Offset 0, canonical program `A397564.P1344736836338881572`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+4*#, #)]` (program `A397564.P1344736836338881572`, by `A397564.P1344736836338881572.correct`). Lean does not check the parsing of the name. -/
def A397564 (n : ℕ) : ℤ :=
  (A397564.P1344736836338881572.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(2*n+4*#, #)]` (program `A397564.P1344736836338881572`, by `A397564.P1344736836338881572.correct`). Lean does not check the parsing of the name. -/
def A397564.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397567.P5368808541288953102

`∑{#}[n, (-1)^#*C(6*n+#, n-#)]`
-/

namespace A397567.P5368808541288953102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A397567.P5368808541288953102

noncomputable section

/-- A397567: a(n) = Sum_{k=0..n} binomial(4*n+2*k-2,k).

Offset 0, canonical program `A397567.P5368808541288953102`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397567 (n : ℕ) : ℤ :=
  A397567.P5368808541288953102.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397567.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397568.P13232104325450482709

`∑{#}[n, (-1)^#*C(6*n+#+1, n-#)]`
-/

namespace A397568.P13232104325450482709
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (6 * n + k + 1) ((n : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A397568.P13232104325450482709

noncomputable section

/-- A397568: a(n) = Sum_{k=0..n} binomial(4*n+2*k-1,k).

Offset 0, canonical program `A397568.P13232104325450482709`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397568 (n : ℕ) : ℤ :=
  A397568.P13232104325450482709.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397568.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397574.P946471567119300380

`eq[n-1, ∑{e}[n, (n-1)/#]]`
-/

namespace A397574.P946471567119300380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), ((n : ℤ) - 1 : ℚ) / (Nat.factorization (f3 n) p : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A397574.P946471567119300380

noncomputable section

/-- A397574: Numbers m such that rad(m)^omega(m) = m.

Offset 1, canonical program `A397574.P946471567119300380`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1260 terms. -/
def A397574 (n : ℕ) : ℤ :=
  (A397574.P946471567119300380.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1260 terms. -/
def A397574.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A397581.P17329834641767745658

`ogf((2x-3x^2+2x^3-3x^8+8x^9-4x^10)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A397581.P17329834641767745658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -3, 2, 0, 0, 0, 0, -3, 8, -4] [1, -5, 9, -7, 2] n

end

end A397581.P17329834641767745658

noncomputable section

/-- A397581: Largest m such that one defective in an m-item set and one in a disjoint 6-item set can always be identified in at most n adaptive tests, each returning the number of defectives in a selected subset (0 if no positive m is feasible).

Offset 2, canonical program `A397581.P17329834641767745658`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397581 (n : ℕ) : ℤ :=
  A397581.P17329834641767745658.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397581.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397582.P4468427538435157681

`3*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=7, a(3)=24`
-/

namespace A397582.P4468427538435157681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 7, 24] fun n a =>
  3 * a (n - 1) + 2 * a (n - 2) - a (n - 3) - a (n - 4)

end

end A397582.P4468427538435157681

noncomputable section

/-- A397582: Number of ways to tile a 2 X n strip with squares, dominoes, and T-shaped tetrominoes.

Offset 0, canonical program `A397582.P4468427538435157681`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397582 (n : ℕ) : ℤ :=
  A397582.P4468427538435157681.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397582.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397583.P3242268447449069761

`3*a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=11`
-/

namespace A397583.P3242268447449069761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 11] fun n a =>
  3 * a (n - 1) + 2 * a (n - 2) - a (n - 3) - a (n - 4)

end

end A397583.P3242268447449069761

noncomputable section

/-- A397583: Number of ways to tile a 2 X n strip with one corner missing, using squares, dominoes, and T-shaped tetrominoes.

Offset 0, canonical program `A397583.P3242268447449069761`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397583 (n : ℕ) : ℤ :=
  A397583.P3242268447449069761.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397583.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397586.P9518495705406750429

`a(n-1)+a(n-3)+a(n-4)+a(n-5)+a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4, a(5)=7, a(6)=11`
-/

namespace A397586.P9518495705406750429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 2, 4, 7, 11] fun n a =>
  a (n - 1) + a (n - 3) + a (n - 4) + a (n - 5) + a (n - 6)

end

end A397586.P9518495705406750429

noncomputable section

/-- A397586: Number of ways to tile a strip of length n with tiles of length equivalent to 1,3,4, or 5 (mod 6).

Offset 0, canonical program `A397586.P9518495705406750429`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397586 (n : ℕ) : ℤ :=
  (A397586.P9518495705406750429.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397586.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397625.P4641049130596082613

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=6, a(2)=24, a(3)=56, a(4)=98, a(5)=152`
-/

namespace A397625.P4641049130596082613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 24, 56, 98, 152] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A397625.P4641049130596082613

noncomputable section

/-- A397625: Coordination sequence of the bcs net.

Offset 0, canonical program `A397625.P4641049130596082613`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397625 (n : ℕ) : ℤ :=
  A397625.P4641049130596082613.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397625.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397626.P13437835896529960750

`a(n-1)²+2*a(n-1)*a(n-2)²` with `a(0)=5, a(1)=45`
-/

namespace A397626.P13437835896529960750
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [5, 45] fun n a =>
  a (n - 1) ^ 2 + 2 * a (n - 1) * a (n - 2) ^ 2

end

end A397626.P13437835896529960750

noncomputable section

/-- A397626: Number of vertex clique partitions of a recursively constructed bridged dual-graph sequence starting with a triangle.

Offset 0, canonical program `A397626.P13437835896529960750`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397626 (n : ℕ) : ℤ :=
  (A397626.P13437835896529960750.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397626.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397649.P12032625565740870012

`ogf((1-x-4x^2-2x^3+2x^4+x^5)/(1-4x-14x^2-4x^3+11x^4+8x^5-x^6-x^7))`
-/

namespace A397649.P12032625565740870012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -4, -2, 2, 1] [1, -4, -14, -4, 11, 8, -1, -1] n

end

end A397649.P12032625565740870012

noncomputable section

/-- A397649: Number of ways to tile a 3 X n strip with squares, dominoes, and crosses.

Offset 0, canonical program `A397649.P12032625565740870012`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397649 (n : ℕ) : ℤ :=
  A397649.P12032625565740870012.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397649.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397679.P9784019202045503934

`ogf((1-4x+6x^2-4x^3+x^4)/(1-9x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A397679.P9784019202045503934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6, -4, 1] [1, -9, 10, -10, 5, -1] n

end

end A397679.P9784019202045503934

noncomputable section

/-- A397679: a(n) is the number of tilings of a 8 X 5n rectangle into I-pentominoes.

Offset 0, canonical program `A397679.P9784019202045503934`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397679 (n : ℕ) : ℤ :=
  A397679.P9784019202045503934.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397679.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397731.P7457786100204349227

`ogf((x+6x^2+32x^3+75x^4+78x^5+49x^6+4x^7-3x^8-3x^9+x^10)/(1-4x+4x^2+3x^3-6x^4+6x^7-3x^8-4x^9+4x^10-x^11))`
-/

namespace A397731.P7457786100204349227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 6, 32, 75, 78, 49, 4, -3, -3, 1] [1, -4, 4, 3, -6, 0, 0, 6, -3, -4, 4, -1] n

end

end A397731.P7457786100204349227

noncomputable section

/-- A397731: a(n) is the number of distinct triples of triangles chosen from n^2 unit triangles of a triangular grid up to rotation and reflection such that no two triangles share a common side.

Offset 1, canonical program `A397731.P7457786100204349227`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A397731 (n : ℕ) : ℤ :=
  A397731.P7457786100204349227.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A397731.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A397733.P809762997915975337

`∑{#}[n, gcd((#+1)^5, n+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397733.P809762997915975337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.gcd ((k + 1) ^ 5) (n + 1)

end

end A397733.P809762997915975337

noncomputable section

/-- A397733: a(n) = Sum_{k=1..n} gcd(k^5,n).

Offset 1, canonical program `A397733.P809762997915975337`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^5, n+1)]` (program `A397733.P809762997915975337`, by `A397733.P809762997915975337.correct`). Lean does not check the parsing of the name. -/
def A397733 (n : ℕ) : ℤ :=
  (A397733.P809762997915975337.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd((#+1)^5, n+1)]` (program `A397733.P809762997915975337`, by `A397733.P809762997915975337.correct`). Lean does not check the parsing of the name. -/
def A397733.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397750.P11650886659018461077

`3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=3, a(5)=3, a(6)=1, a(7)=6, a(8)=4`
-/

namespace A397750.P11650886659018461077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 1, 3, 3, 1, 6, 4] fun n a =>
  3 * a (n - 3) - 3 * a (n - 6) + a (n - 9)

end

end A397750.P11650886659018461077

noncomputable section

/-- A397750: Number of minimum independent dominating sets in the n-path graph.

Offset 0, canonical program `A397750.P11650886659018461077`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397750 (n : ℕ) : ℤ :=
  A397750.P11650886659018461077.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397750.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397751.P13062730902191877539

`3*a(n-3)-3*a(n-6)+a(n-9)` with `a(0)=3, a(1)=0, a(2)=2, a(3)=3, a(4)=2, a(5)=5, a(6)=3, a(7)=7, a(8)=8`
-/

namespace A397751.P13062730902191877539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 0, 2, 3, 2, 5, 3, 7, 8] fun n a =>
  3 * a (n - 3) - 3 * a (n - 6) + a (n - 9)

end

end A397751.P13062730902191877539

noncomputable section

/-- A397751: Number of minimum independent dominating sets in the n-cycle graph.

Offset 0, canonical program `A397751.P13062730902191877539`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397751 (n : ℕ) : ℤ :=
  A397751.P13062730902191877539.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397751.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397752.P6709378289792760726

`ogf((x^2-2x^4-2x^5-2x^6+x^7+2x^8+2x^9+2x^10-x^12)/(1-x-3x^2+x^3+x^4+2x^5+3x^6-x^8-x^9-2x^10+x^12))`
-/

namespace A397752.P6709378289792760726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, -2, -2, -2, 1, 2, 2, 2, 0, -1] [1, -1, -3, 1, 1, 2, 3, 0, -1, -1, -2, 0, 1] n

end

end A397752.P6709378289792760726

noncomputable section

/-- A397752: Number of unlabeled bridgeless polygonal snake graphs with n vertices.

Offset 1, canonical program `A397752.P6709378289792760726`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397752 (n : ℕ) : ℤ :=
  A397752.P6709378289792760726.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397752.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397757.P7073493250673476325

`a(n-4)+15` with `a(0)=6, a(1)=9, a(2)=14, a(3)=17, a(4)=21, a(5)=24, a(6)=29, a(7)=32, a(8)=36, a(9)=40`
-/

namespace A397757.P7073493250673476325
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6, 9, 14, 17, 21, 24, 29, 32, 36, 40] fun n a =>
  a (n - 4) + 15

end

end A397757.P7073493250673476325

noncomputable section

/-- A397757: Maximum length of a snake polyomino in a 6 X n rectangle.

Offset 1, canonical program `A397757.P7073493250673476325`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397757 (n : ℕ) : ℤ :=
  (A397757.P7073493250673476325.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397757.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397768.P10342280064419444199

`∑{digits}[n, 2^#]`
-/

namespace A397768.P10342280064419444199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).sum

end

end A397768.P10342280064419444199

noncomputable section

/-- A397768: a(n) = sum of powers of 2 where the exponents are the digits of n.

Offset 0, canonical program `A397768.P10342280064419444199`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397768 (n : ℕ) : ℤ :=
  (A397768.P10342280064419444199.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397768.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A397792.P18121253684873005119

`2*a(n-1)+6*a(n-2)-2*a(n-3)-4*a(n-4)+a(n-6)` with `a(0)=1, a(1)=6, a(2)=16, a(3)=63, a(4)=206, a(5)=735`
-/

namespace A397792.P18121253684873005119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 16, 63, 206, 735] fun n a =>
  2 * a (n - 1) + 6 * a (n - 2) - 2 * a (n - 3) - 4 * a (n - 4) + a (n - 6)

end

end A397792.P18121253684873005119

noncomputable section

/-- A397792: Number of ways to tile a 2 X n strip with alternate corners missing, using squares, dominoes, and Z-shaped tetrominoes.

Offset 2, canonical program `A397792.P18121253684873005119`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397792 (n : ℕ) : ℤ :=
  A397792.P18121253684873005119.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397792.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397793.P2151155837396120395

`2*a(n-1)+6*a(n-2)-2*a(n-3)-4*a(n-4)+a(n-6)` with `a(0)=2, a(1)=4, a(2)=19, a(3)=58, a(4)=214, a(5)=722`
-/

namespace A397793.P2151155837396120395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 4, 19, 58, 214, 722] fun n a =>
  2 * a (n - 1) + 6 * a (n - 2) - 2 * a (n - 3) - 4 * a (n - 4) + a (n - 6)

end

end A397793.P2151155837396120395

noncomputable section

/-- A397793: Number of ways to tile a 2 X n strip with both bottom corners missing, using squares, dominoes, and Z-shaped tetrominoes.

Offset 2, canonical program `A397793.P2151155837396120395`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397793 (n : ℕ) : ℤ :=
  A397793.P2151155837396120395.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397793.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397803.P13251402341683626943

`2^((3^n-1)/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397803.P13251402341683626943
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (((3 ^ n : ℤ) - 1 : ℚ) / 2 : ℝ)

end

end A397803.P13251402341683626943

noncomputable section

/-- A397803: a(n) = 2^((3^n - 1)/2).

Offset 0, canonical program `A397803.P13251402341683626943`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397803 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A397803.P13251402341683626943.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397803.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397812.P16094429491674660988

`ogf((x-2x^2-3x^3+2x^4-10x^5)/(1-2x-6x^2+4x^3-11x^4-2x^5))`
-/

namespace A397812.P16094429491674660988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, -3, 2, -10] [1, -2, -6, 4, -11, -2] n

end

end A397812.P16094429491674660988

noncomputable section

/-- A397812: Number of tilings of a 3 X n rectangle, with all four corners removed, using dominoes and right trominoes.

Offset 1, canonical program `A397812.P16094429491674660988`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397812 (n : ℕ) : ℤ :=
  A397812.P16094429491674660988.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397812.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397834.P2328111263137310151

`ogf(x^6/(1-4x+5x^2-4x^3+5x^4-4x^5+5x^6-2x^7))`
-/

namespace A397834.P2328111263137310151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -4, 5, -4, 5, -4, 5, -2] n

end

end A397834.P2328111263137310151

noncomputable section

/-- A397834: Number of binary words of length n containing the consecutive word ababab.

Offset 0, canonical program `A397834.P2328111263137310151`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397834 (n : ℕ) : ℤ :=
  A397834.P2328111263137310151.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397834.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397837.P11095280767987462011

`3*a(n-1)-a(n-3)+3*a(n-4)-a(n-6)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=27, a(4)=81, a(5)=243`
-/

namespace A397837.P11095280767987462011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 9, 27, 81, 243] fun n a =>
  3 * a (n - 1) - a (n - 3) + 3 * a (n - 4) - a (n - 6)

end

end A397837.P11095280767987462011

noncomputable section

/-- A397837: Number of ternary words of length n over {a,b,c} avoiding the consecutive word abcabc.

Offset 0, canonical program `A397837.P11095280767987462011`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397837 (n : ℕ) : ℤ :=
  A397837.P11095280767987462011.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397837.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397885.P5247711163925932801

`ogf((1-4x+6x^2-4x^3+x^4)/(1-8x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A397885.P5247711163925932801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6, -4, 1] [1, -8, 10, -10, 5, -1] n

end

end A397885.P5247711163925932801

noncomputable section

/-- A397885: a(n) is the number of tilings of a 7 X 5n rectangle into I-pentominoes.

Offset 0, canonical program `A397885.P5247711163925932801`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397885 (n : ℕ) : ℤ :=
  A397885.P5247711163925932801.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397885.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397936.P6278991263813186484

`floor(3*7^n/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397936.P6278991263813186484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * 7 ^ n : ℚ) / 4⌋

end

end A397936.P6278991263813186484

noncomputable section

/-- A397936: a(n) = floor(3*7^n/4).

Offset 0, canonical program `A397936.P6278991263813186484`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(3*7^n/4)` (program `A397936.P6278991263813186484`, by `A397936.P6278991263813186484.correct`). Lean does not check the parsing of the name. -/
def A397936 (n : ℕ) : ℤ :=
  A397936.P6278991263813186484.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(3*7^n/4)` (program `A397936.P6278991263813186484`, by `A397936.P6278991263813186484.correct`). Lean does not check the parsing of the name. -/
def A397936.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397937.P17930148176934407746

`floor(7^n/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A397937.P17930148176934407746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(7 ^ n : ℚ) / 4⌋

end

end A397937.P17930148176934407746

noncomputable section

/-- A397937: a(n) = floor(7^n/4).

Offset 0, canonical program `A397937.P17930148176934407746`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(7^n/4)` (program `A397937.P17930148176934407746`, by `A397937.P17930148176934407746.correct`). Lean does not check the parsing of the name. -/
def A397937 (n : ℕ) : ℤ :=
  A397937.P17930148176934407746.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(7^n/4)` (program `A397937.P17930148176934407746`, by `A397937.P17930148176934407746.correct`). Lean does not check the parsing of the name. -/
def A397937.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A397951.P3669488581701964349

`ogf((2x^2+4x^3+4x^4-8x^5+2x^6+12x^7-18x^8-8x^9-8x^12)/(1-2x^2-x^4-2x^6))`
-/

namespace A397951.P3669488581701964349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 4, 4, -8, 2, 12, -18, -8, 0, 0, -8] [1, 0, -2, 0, -1, 0, -2] n

end

end A397951.P3669488581701964349

noncomputable section

/-- A397951: Number of tilings of a 4 X n rectangle using L and T tetrominoes that are indecomposable with respect to the second dimension.

Offset 0, canonical program `A397951.P3669488581701964349`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397951 (n : ℕ) : ℤ :=
  A397951.P3669488581701964349.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397951.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397964.P12176005208145015486

`ogf((136x+16x^2+40x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A397964.P12176005208145015486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 136, 16, 40] [1, -4, 6, -4, 1] n

end

end A397964.P12176005208145015486

noncomputable section

/-- A397964: Number of points with even coordinate sum in the 4-dimensional hypercube [-n,n]^4 having an odd number of lattice neighbors inside the hypercube.

Offset 1, canonical program `A397964.P12176005208145015486`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397964 (n : ℕ) : ℤ :=
  A397964.P12176005208145015486.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397964.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397966.P15240515736226113104

`61*((-1)^(n+1)+1)+40*n*(n+1)*(2*n*(n+1)+5)`
-/

namespace A397966.P15240515736226113104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  61 * ((-1) ^ (n + 1) + 1) + (40 * n * (n + 1) * (2 * n * (n + 1) + 5) : ℤ)

end

end A397966.P15240515736226113104

noncomputable section

/-- A397966: Number of points with even coordinate sum in the 5-dimensional hypercube [-n,n]^5 having an odd number of lattice neighbors inside the hypercube.

Offset 1, canonical program `A397966.P15240515736226113104`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397966 (n : ℕ) : ℤ :=
  A397966.P15240515736226113104.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397966.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397972.P716944389194268233

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=9, a(4)=15`
-/

namespace A397972.P716944389194268233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 9, 15] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397972.P716944389194268233

noncomputable section

/-- A397972: Lower (1,1/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397972.P716944389194268233`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397972 (n : ℕ) : ℤ :=
  A397972.P716944389194268233.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397972.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397973.P2204164977154397390

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=9, a(4)=16`
-/

namespace A397973.P2204164977154397390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 9, 16] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397973.P2204164977154397390

noncomputable section

/-- A397973: Upper (1,1/3) midsequence of midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397973.P2204164977154397390`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397973 (n : ℕ) : ℤ :=
  A397973.P2204164977154397390.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397973.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397974.P13932353562097098142

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=12, a(4)=20`
-/

namespace A397974.P13932353562097098142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 12, 20] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397974.P13932353562097098142

noncomputable section

/-- A397974: Lower (1,2/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397974.P13932353562097098142`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397974 (n : ℕ) : ℤ :=
  A397974.P13932353562097098142.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397974.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397975.P7737740424573854809

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=12, a(4)=21`
-/

namespace A397975.P7737740424573854809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 6, 12, 21] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397975.P7737740424573854809

noncomputable section

/-- A397975: Upper (1,2/3) midsequence triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397975.P7737740424573854809`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397975 (n : ℕ) : ℤ :=
  A397975.P7737740424573854809.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397975.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397976.P16780566254008084014

`ogf((2x+5x^2+x^3)/(1-2x+2x^3-x^4))`
-/

namespace A397976.P16780566254008084014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 5, 1] [1, -2, 0, 2, -1] n

end

end A397976.P16780566254008084014

noncomputable section

/-- A397976: Lower (1,3/2) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397976.P16780566254008084014`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397976 (n : ℕ) : ℤ :=
  A397976.P16780566254008084014.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397976.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397977.P4810330953495025307

`ogf((3x+3x^2+2x^3)/(1-2x+2x^3-x^4))`
-/

namespace A397977.P4810330953495025307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3, 2] [1, -2, 0, 2, -1] n

end

end A397977.P4810330953495025307

noncomputable section

/-- A397977: Upper (1,3/2) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397977.P4810330953495025307`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397977 (n : ℕ) : ℤ :=
  A397977.P4810330953495025307.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397977.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397978.P337987089045620854

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=12, a(4)=21`
-/

namespace A397978.P337987089045620854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 12, 21] fun n a =>
  3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)

end

end A397978.P337987089045620854

noncomputable section

/-- A397978: Lower (1/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397978.P337987089045620854`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397978 (n : ℕ) : ℤ :=
  A397978.P337987089045620854.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397978.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397979.P1436968017955477644

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=12, a(4)=21`
-/

namespace A397979.P1436968017955477644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 6, 12, 21] fun n a =>
  3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)

end

end A397979.P1436968017955477644

noncomputable section

/-- A397979: Upper (1/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397979.P1436968017955477644`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397979 (n : ℕ) : ℤ :=
  A397979.P1436968017955477644.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397979.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397980.P11192333638417042657

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=11, a(4)=19`
-/

namespace A397980.P11192333638417042657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 11, 19] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397980.P11192333638417042657

noncomputable section

/-- A397980: Lower (1/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397980.P11192333638417042657`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397980 (n : ℕ) : ℤ :=
  A397980.P11192333638417042657.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397980.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397981.P14393984382924941802

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=11, a(4)=20`
-/

namespace A397981.P14393984382924941802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 11, 20] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397981.P14393984382924941802

noncomputable section

/-- A397981: Upper (1/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397981.P14393984382924941802`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397981 (n : ℕ) : ℤ :=
  A397981.P14393984382924941802.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397981.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397982.P9815716747188698397

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=13, a(4)=22`
-/

namespace A397982.P9815716747188698397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 13, 22] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397982.P9815716747188698397

noncomputable section

/-- A397982: Lower (2/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397982.P9815716747188698397`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397982 (n : ℕ) : ℤ :=
  A397982.P9815716747188698397.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397982.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397983.P11012610200060332783

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=13, a(4)=23`
-/

namespace A397983.P11012610200060332783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 6, 13, 23] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A397983.P11012610200060332783

noncomputable section

/-- A397983: Upper (2/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397983.P11012610200060332783`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397983 (n : ℕ) : ℤ :=
  A397983.P11012610200060332783.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397983.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397984.P7444801838713330577

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=8, a(3)=18, a(4)=31`
-/

namespace A397984.P7444801838713330577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 8, 18, 31] fun n a =>
  3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)

end

end A397984.P7444801838713330577

noncomputable section

/-- A397984: Lower (3/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397984.P7444801838713330577`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397984 (n : ℕ) : ℤ :=
  A397984.P7444801838713330577.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397984.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397985.P8730540323721886037

`3*a(n-1)-4*a(n-2)+4*a(n-3)-3*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=9, a(3)=18, a(4)=31`
-/

namespace A397985.P8730540323721886037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 9, 18, 31] fun n a =>
  3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 3 * a (n - 4) + a (n - 5)

end

end A397985.P8730540323721886037

noncomputable section

/-- A397985: Upper (3/2,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397985.P8730540323721886037`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397985 (n : ℕ) : ℤ :=
  A397985.P8730540323721886037.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397985.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397986.P1150084781746270266

`ogf((2x^2+2x^3+2x^4+x^5)/(1-2x+2x^2-3x^3+3x^4-2x^5+2x^6-x^7))`
-/

namespace A397986.P1150084781746270266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 2, 2, 1] [1, -2, 2, -3, 3, -2, 2, -1] n

end

end A397986.P1150084781746270266

noncomputable section

/-- A397986: Lower (1/2,1/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397986.P1150084781746270266`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397986 (n : ℕ) : ℤ :=
  A397986.P1150084781746270266.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397986.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397987.P2444541635780282240

`ogf((x+x^2+x^3+x^4-x^5+x^6+2x^8+x^10)/(1-2x+x^2-x^3+2x^4-x^5+x^6-2x^7+x^8-x^9+2x^10-x^11))`
-/

namespace A397987.P2444541635780282240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1, 1, -1, 1, 0, 2, 0, 1] [1, -2, 1, -1, 2, -1, 1, -2, 1, -1, 2, -1] n

end

end A397987.P2444541635780282240

noncomputable section

/-- A397987: Upper (1/2,1/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397987.P2444541635780282240`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397987 (n : ℕ) : ℤ :=
  A397987.P2444541635780282240.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397987.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397988.P6500741524793332240

`ogf((3x^2+3x^3+2x^4)/(1-x-x^2+x^4+x^5-x^6))`
-/

namespace A397988.P6500741524793332240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 3, 2] [1, -1, -1, 0, 1, 1, -1] n

end

end A397988.P6500741524793332240

noncomputable section

/-- A397988: Lower (1/3,1/2) midsequence of triangular numbers (A000217) and squares (A000290).

Offset 0, canonical program `A397988.P6500741524793332240`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397988 (n : ℕ) : ℤ :=
  A397988.P6500741524793332240.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397988.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397989.P6481869229831735829

`2*a(n-1)-a(n-2)+a(n-6)-2*a(n-7)+a(n-8)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=12, a(5)=18, a(6)=25, a(7)=34`
-/

namespace A397989.P6481869229831735829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 7, 12, 18, 25, 34] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + a (n - 8)

end

end A397989.P6481869229831735829

noncomputable section

/-- A397989: Upper (1/3,1/2) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397989.P6481869229831735829`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397989 (n : ℕ) : ℤ :=
  A397989.P6481869229831735829.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397989.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397990.P7415381113754661748

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=9`
-/

namespace A397990.P7415381113754661748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4, 9] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A397990.P7415381113754661748

noncomputable section

/-- A397990: Upper (1,1/4) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A397990.P7415381113754661748`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397990 (n : ℕ) : ℤ :=
  A397990.P7415381113754661748.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A397990.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A397992.P908718672811135047

`∑[∏{e}[1+n, #+1]+n]`
-/

namespace A397992.P908718672811135047
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1) + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A397992.P908718672811135047

noncomputable section

/-- A397992: Antidiagonal sums of the array A397991.

Offset 0, canonical program `A397992.P908718672811135047`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397992 (n : ℕ) : ℤ :=
  (A397992.P908718672811135047.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A397992.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398005.P13434247587899075503

`ogf((3-6x-6x^2)/(1-6x+6x^2+9x^3))`
-/

namespace A398005.P13434247587899075503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -6, -6] [1, -6, 6, 9] n

end

end A398005.P13434247587899075503

noncomputable section

/-- A398005: Number of domino towers in 3 dimensions consisting of n blocks 2 X 1 X 1, connected and supported, counted up to horizontal translation.

Offset 1, canonical program `A398005.P13434247587899075503`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398005 (n : ℕ) : ℤ :=
  A398005.P13434247587899075503.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398005.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398046.P7663509019647342517

`ogf((x+x^2+2x^3+2x^5+x^6+x^7+x^8)/(1-3x+4x^2-4x^3+4x^4-4x^5+4x^6-4x^7+3x^8-x^9))`
-/

namespace A398046.P7663509019647342517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, 0, 2, 1, 1, 1] [1, -3, 4, -4, 4, -4, 4, -4, 3, -1] n

end

end A398046.P7663509019647342517

noncomputable section

/-- A398046: Lower (1/4,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398046.P7663509019647342517`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398046 (n : ℕ) : ℤ :=
  A398046.P7663509019647342517.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398046.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398047.P589683845263453085

`ceil(n*(9*n+1)/8)`
-/

namespace A398047.P589683845263453085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (9 * n + 1) : ℚ) / 8⌉

end

end A398047.P589683845263453085

noncomputable section

/-- A398047: Upper (1/4,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398047.P589683845263453085`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398047 (n : ℕ) : ℤ :=
  A398047.P589683845263453085.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398047.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398048.P5558449680456029094

`floor(n*(11*n+3)/8)`
-/

namespace A398048.P5558449680456029094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (11 * n + 3) : ℚ) / 8⌋

end

end A398048.P5558449680456029094

noncomputable section

/-- A398048: Lower (3/4,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398048.P5558449680456029094`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398048 (n : ℕ) : ℤ :=
  A398048.P5558449680456029094.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398048.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398049.P14499983896851003961

`ogf((2x+x^2+x^3+2x^4+x^5+x^6+2x^7+x^8)/(1-3x+4x^2-4x^3+4x^4-4x^5+4x^6-4x^7+3x^8-x^9))`
-/

namespace A398049.P14499983896851003961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 1, 2, 1, 1, 2, 1] [1, -3, 4, -4, 4, -4, 4, -4, 3, -1] n

end

end A398049.P14499983896851003961

noncomputable section

/-- A398049: Upper (3/4,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398049.P14499983896851003961`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398049 (n : ℕ) : ℤ :=
  A398049.P14499983896851003961.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398049.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398050.P13579806818623534660

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=7, a(4)=13, a(5)=20, a(6)=28`
-/

namespace A398050.P13579806818623534660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 3, 7, 13, 20, 28] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398050.P13579806818623534660

noncomputable section

/-- A398050: Lower (1,1/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398050.P13579806818623534660`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398050 (n : ℕ) : ℤ :=
  A398050.P13579806818623534660.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398050.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398051.P3331619900421333348

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=4, a(3)=8, a(4)=14, a(5)=20, a(6)=29`
-/

namespace A398051.P3331619900421333348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 4, 8, 14, 20, 29] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398051.P3331619900421333348

noncomputable section

/-- A398051: Upper (1,1/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398051.P3331619900421333348`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398051 (n : ℕ) : ℤ :=
  A398051.P3331619900421333348.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398051.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398052.P13299476155714020316

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=9, a(4)=16, a(5)=25, a(6)=35`
-/

namespace A398052.P13299476155714020316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 9, 16, 25, 35] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398052.P13299476155714020316

noncomputable section

/-- A398052: Lower (1,2/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398052.P13299476155714020316`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398052 (n : ℕ) : ℤ :=
  A398052.P13299476155714020316.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398052.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398053.P15641591372993690275

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=10, a(4)=17, a(5)=25, a(6)=36`
-/

namespace A398053.P15641591372993690275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 10, 17, 25, 36] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398053.P15641591372993690275

noncomputable section

/-- A398053: Upper (1,2/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398053.P15641591372993690275`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398053 (n : ℕ) : ℤ :=
  A398053.P15641591372993690275.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398053.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398054.P7192411579253713733

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=11, a(4)=19, a(5)=30, a(6)=42`
-/

namespace A398054.P7192411579253713733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 11, 19, 30, 42] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398054.P7192411579253713733

noncomputable section

/-- A398054: Lower (1,3/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398054.P7192411579253713733`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398054 (n : ℕ) : ℤ :=
  A398054.P7192411579253713733.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398054.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398055.P7592882292166257935

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=12, a(4)=20, a(5)=30, a(6)=43`
-/

namespace A398055.P7592882292166257935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 6, 12, 20, 30, 43] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398055.P7592882292166257935

noncomputable section

/-- A398055: Upper (1,3/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398055.P7592882292166257935`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398055 (n : ℕ) : ℤ :=
  A398055.P7592882292166257935.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398055.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398056.P10782441881184105247

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=13, a(4)=22, a(5)=35, a(6)=49`
-/

namespace A398056.P10782441881184105247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 13, 22, 35, 49] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398056.P10782441881184105247

noncomputable section

/-- A398056: Lower (1,4/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398056.P10782441881184105247`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398056 (n : ℕ) : ℤ :=
  A398056.P10782441881184105247.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398056.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398057.P7266038583036540664

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=7, a(3)=14, a(4)=23, a(5)=35, a(6)=50`
-/

namespace A398057.P7266038583036540664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 7, 14, 23, 35, 50] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398057.P7266038583036540664

noncomputable section

/-- A398057: Upper (1,4/5) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398057.P7266038583036540664`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398057 (n : ℕ) : ℤ :=
  A398057.P7266038583036540664.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398057.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398058.P73160130068751543

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=8, a(3)=18, a(4)=31`
-/

namespace A398058.P73160130068751543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 8, 18, 31] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A398058.P73160130068751543

noncomputable section

/-- A398058: Lower (1,4/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398058.P73160130068751543`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398058 (n : ℕ) : ℤ :=
  A398058.P73160130068751543.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398058.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398059.P16397645256083524581

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=9, a(3)=18, a(4)=32`
-/

namespace A398059.P16397645256083524581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 9, 18, 32] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A398059.P16397645256083524581

noncomputable section

/-- A398059: Upper (1,4/3) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398059.P16397645256083524581`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398059 (n : ℕ) : ℤ :=
  A398059.P16397645256083524581.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398059.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398060.P18309468618007377721

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=10, a(4)=18, a(5)=28, a(6)=40`
-/

namespace A398060.P18309468618007377721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 10, 18, 28, 40] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398060.P18309468618007377721

noncomputable section

/-- A398060: Lower (1/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398060.P18309468618007377721`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398060 (n : ℕ) : ℤ :=
  A398060.P18309468618007377721.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398060.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398061.P3303424021516592682

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=5, a(3)=11, a(4)=18, a(5)=28, a(6)=41`
-/

namespace A398061.P3303424021516592682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 5, 11, 18, 28, 41] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398061.P3303424021516592682

noncomputable section

/-- A398061: Upper (1/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398061.P3303424021516592682`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398061 (n : ℕ) : ℤ :=
  A398061.P3303424021516592682.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398061.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398083.P12615553176713925664

`(2^n)%73`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398083.P12615553176713925664
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n % 73

end

end A398083.P12615553176713925664

noncomputable section

/-- A398083: a(n) = 2^n mod 73.

Offset 0, canonical program `A398083.P12615553176713925664`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n)%73` (program `A398083.P12615553176713925664`, by `A398083.P12615553176713925664.correct`). Lean does not check the parsing of the name. -/
def A398083 (n : ℕ) : ℤ :=
  (A398083.P12615553176713925664.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n)%73` (program `A398083.P12615553176713925664`, by `A398083.P12615553176713925664.correct`). Lean does not check the parsing of the name. -/
def A398083.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398084.P3058219852828067056

`(3^n)%73`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398084.P3058219852828067056
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n % 73

end

end A398084.P3058219852828067056

noncomputable section

/-- A398084: a(n) = 3^n mod 73.

Offset 0, canonical program `A398084.P3058219852828067056`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3^n)%73` (program `A398084.P3058219852828067056`, by `A398084.P3058219852828067056.correct`). Lean does not check the parsing of the name. -/
def A398084 (n : ℕ) : ℤ :=
  (A398084.P3058219852828067056.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3^n)%73` (program `A398084.P3058219852828067056`, by `A398084.P3058219852828067056.correct`). Lean does not check the parsing of the name. -/
def A398084.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398104.P9560857359750963102

`ogf((1+2x+3x^2+3x^3-21x^5-6x^6-18x^8-5x^9-2x^10-3x^11-2x^13)/(1-3x^2-3x^3-12x^4-7x^5+20x^6-2x^8+15x^9+4x^10+3x^11+4x^12+2x^13+2x^14))`
-/

namespace A398104.P9560857359750963102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 3, 0, -21, -6, 0, -18, -5, -2, -3, 0, -2] [1, 0, -3, -3, -12, -7, 20, 0, -2, 15, 4, 3, 4, 2, 2] n

end

end A398104.P9560857359750963102

noncomputable section

/-- A398104: Number of minimal dominating sets in the 3 X n king graph.

Offset 0, canonical program `A398104.P9560857359750963102`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398104 (n : ℕ) : ℤ :=
  A398104.P9560857359750963102.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398104.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398136.P16405717770834090747

`row(n)!*row(n)^(row(n)-col(n))/(row(n)-col(n))!`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398136.P16405717770834090747
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (SequenceMachineLib.triRow n) : ℚ) * (SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) / (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)

end

end A398136.P16405717770834090747

noncomputable section

/-- A398136: Triangle read by rows: T(n, k) = n! * n^(n - k) / (n - k)!.

Offset 0, canonical program `A398136.P16405717770834090747`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398136.anchor (n : ℕ) : (A398136 n : ℚ) = (Nat.factorial (SequenceMachineLib.triRow n) : ℚ) * (SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) / (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)` in `Proof.A398.A398136`. -/
def A398136 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398136.P16405717770834090747.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398136.anchor (n : ℕ) : (A398136 n : ℚ) = (Nat.factorial (SequenceMachineLib.triRow n) : ℚ) * (SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) / (Nat.factorial ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat : ℚ)` in `Proof.A398.A398136`. -/
def A398136.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398137.P11904510586614224668

`ogf(1/(1-6x+7x^2+6x^3+x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398137.P11904510586614224668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -6, 7, 6, 1] n

end

end A398137.P11904510586614224668

noncomputable section

/-- A398137: Expansion of generating function x / (1 - 3*x - x^2)^2.

Offset 1, canonical program `A398137.P11904510586614224668`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+7x^2+6x^3+x^4))` (program `A398137.P11904510586614224668`, by `A398137.P11904510586614224668.correct`). Lean does not check the parsing of the name. -/
def A398137 (n : ℕ) : ℤ :=
  A398137.P11904510586614224668.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+7x^2+6x^3+x^4))` (program `A398137.P11904510586614224668`, by `A398137.P11904510586614224668.correct`). Lean does not check the parsing of the name. -/
def A398137.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398146.P14218719280205801311

`ogf(1/(1-10x+23x^2+10x^3+x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398146.P14218719280205801311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 23, 10, 1] n

end

end A398146.P14218719280205801311

noncomputable section

/-- A398146: Expansion of generating function x / (1 - 5*x - x^2)^2.

Offset 1, canonical program `A398146.P14218719280205801311`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+23x^2+10x^3+x^4))` (program `A398146.P14218719280205801311`, by `A398146.P14218719280205801311.correct`). Lean does not check the parsing of the name. -/
def A398146 (n : ℕ) : ℤ :=
  A398146.P14218719280205801311.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+23x^2+10x^3+x^4))` (program `A398146.P14218719280205801311`, by `A398146.P14218719280205801311.correct`). Lean does not check the parsing of the name. -/
def A398146.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398147.P855889425603038055

`ogf(1/(1-10x+27x^2-10x^3+x^4))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398147.P855889425603038055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, 27, -10, 1] n

end

end A398147.P855889425603038055

noncomputable section

/-- A398147: Expansion of generating function x/(1-5*x+x^2)^2.

Offset 1, canonical program `A398147.P855889425603038055`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+27x^2-10x^3+x^4))` (program `A398147.P855889425603038055`, by `A398147.P855889425603038055.correct`). Lean does not check the parsing of the name. -/
def A398147 (n : ℕ) : ℤ :=
  A398147.P855889425603038055.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+27x^2-10x^3+x^4))` (program `A398147.P855889425603038055`, by `A398147.P855889425603038055.correct`). Lean does not check the parsing of the name. -/
def A398147.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398152.P17962725921577737400

`n+1+ceil(n*(n+1)/4)+floor(n/2)`
-/

namespace A398152.P17962725921577737400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + ⌈(n * (n + 1) : ℚ) / 4⌉ + ⌊(n : ℚ) / 2⌋

end

end A398152.P17962725921577737400

noncomputable section

/-- A398152: a(n) is the least positive integer k for which there exists a composition of k of depth n, where at each iteration the consecutive absolute differences must be nonzero and pairwise distinct and may then be permuted arbitrarily.

Offset 0, canonical program `A398152.P17962725921577737400`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398152 (n : ℕ) : ℤ :=
  A398152.P17962725921577737400.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398152.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398157.P17234946050504197489

`ogf((5+3x+x^2+7x^3+3x^4)/(1-2x^3+x^6))`
-/

namespace A398157.P17234946050504197489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 3, 1, 7, 3] [1, 0, 0, -2, 0, 0, 1] n

end

end A398157.P17234946050504197489

noncomputable section

/-- A398157: a(n) = n/3 if n == 0 (mod 3), 4n+1 if n == 1 (mod 3), 2n-1 if n == 2 (mod 3).

Offset 1, canonical program `A398157.P17234946050504197489`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398157 (n : ℕ) : ℤ :=
  A398157.P17234946050504197489.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398157.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398190.P18190335037349440086

`n!*∑{#}[n, (2*n)^#/#!]`
-/

namespace A398190.P18190335037349440086
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), ((2 * n) ^ k : ℚ) / (Nat.factorial k : ℚ))

end

end A398190.P18190335037349440086

noncomputable section

/-- A398190: a(n) = exp(2 * n) * Gamma(1 + n, 2 * n). Central terms of A398187.

Offset 0, canonical program `A398190.P18190335037349440086`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398190 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398190.P18190335037349440086.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398190.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398191.P10111208085503777003

`n!*∑{#}[n, (n+4)^#/#!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398191.P10111208085503777003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (f1 n + 1), ((n + 4) ^ k : ℚ) / (Nat.factorial k : ℚ))

end

end A398191.P10111208085503777003

noncomputable section

/-- A398191: a(n) = n! * Sum_{j=0..n} (n + 4)^j / j!. Column 4 of A398187.

Offset 0, canonical program `A398191.P10111208085503777003`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398191.anchor (n : ℕ) : (A398191 n : ℚ) = (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (n + 1), ((n + 4) ^ k : ℚ) / (Nat.factorial k : ℚ))` in `Proof.A398.A398191`. -/
def A398191 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398191.P10111208085503777003.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398191.anchor (n : ℕ) : (A398191 n : ℚ) = (Nat.factorial n : ℚ) * (∑ k ∈ Finset.range (n + 1), ((n + 4) ^ k : ℚ) / (Nat.factorial k : ℚ))` in `Proof.A398.A398191`. -/
def A398191.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398196.P18069537770610953232

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=11, a(4)=20, a(5)=31, a(6)=44`
-/

namespace A398196.P18069537770610953232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 11, 20, 31, 44] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398196.P18069537770610953232

noncomputable section

/-- A398196: Lower (2/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398196.P18069537770610953232`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398196 (n : ℕ) : ℤ :=
  A398196.P18069537770610953232.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398196.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398197.P8402238629596888663

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=12, a(4)=20, a(5)=31, a(6)=45`
-/

namespace A398197.P8402238629596888663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 6, 12, 20, 31, 45] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398197.P8402238629596888663

noncomputable section

/-- A398197: Upper (2/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398197.P8402238629596888663`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398197 (n : ℕ) : ℤ :=
  A398197.P8402238629596888663.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398197.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398198.P10368690461500215663

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=12, a(4)=22, a(5)=34, a(6)=48`
-/

namespace A398198.P10368690461500215663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 5, 12, 22, 34, 48] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398198.P10368690461500215663

noncomputable section

/-- A398198: Lower (3/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398198.P10368690461500215663`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398198 (n : ℕ) : ℤ :=
  A398198.P10368690461500215663.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398198.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398199.P5789237725707641896

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=6, a(3)=13, a(4)=22, a(5)=34, a(6)=49`
-/

namespace A398199.P5789237725707641896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 6, 13, 22, 34, 49] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398199.P5789237725707641896

noncomputable section

/-- A398199: Upper (3/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398199.P5789237725707641896`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398199 (n : ℕ) : ℤ :=
  A398199.P5789237725707641896.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398199.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398200.P3776530324586389120

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=13, a(4)=24, a(5)=37, a(6)=52`
-/

namespace A398200.P3776530324586389120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 13, 24, 37, 52] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398200.P3776530324586389120

noncomputable section

/-- A398200: Lower (4/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398200.P3776530324586389120`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398200 (n : ℕ) : ℤ :=
  A398200.P3776530324586389120.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398200.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398201.P17485533436528189980

`2*a(n-1)-a(n-2)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=0, a(1)=2, a(2)=7, a(3)=14, a(4)=24, a(5)=37, a(6)=53`
-/

namespace A398201.P17485533436528189980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 7, 14, 24, 37, 53] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A398201.P17485533436528189980

noncomputable section

/-- A398201: Upper (4/5,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398201.P17485533436528189980`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398201 (n : ℕ) : ℤ :=
  A398201.P17485533436528189980.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398201.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398202.P5570466732706551257

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=2, a(2)=8, a(3)=17, a(4)=29`
-/

namespace A398202.P5570466732706551257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2, 8, 17, 29] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A398202.P5570466732706551257

noncomputable section

/-- A398202: Lower (4/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398202.P5570466732706551257`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398202 (n : ℕ) : ℤ :=
  A398202.P5570466732706551257.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398202.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398203.P13519331803441787108

`2*a(n-1)-a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=0, a(1)=3, a(2)=8, a(3)=17, a(4)=30`
-/

namespace A398203.P13519331803441787108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 8, 17, 30] fun n a =>
  2 * a (n - 1) - a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A398203.P13519331803441787108

noncomputable section

/-- A398203: Upper (4/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398203.P13519331803441787108`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398203 (n : ℕ) : ℤ :=
  A398203.P13519331803441787108.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398203.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398204.P14484470933449480928

`ogf((3x^2+x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398204.P14484470933449480928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 3, 1, 1] [1, -2, 1, -1, 2, -1] n

end

end A398204.P14484470933449480928

noncomputable section

/-- A398204: Lower (-1/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398204.P14484470933449480928`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398204 (n : ℕ) : ℤ :=
  A398204.P14484470933449480928.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398204.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398205.P11638134174617533476

`ogf((x+x^2+2x^3+x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398205.P11638134174617533476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 2, 1] [1, -2, 1, -1, 2, -1] n

end

end A398205.P11638134174617533476

noncomputable section

/-- A398205: Upper (-1/3,1) midsequence of triangular numbers (A000217) and squares (A000290); see Comments.

Offset 0, canonical program `A398205.P11638134174617533476`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398205 (n : ℕ) : ℤ :=
  A398205.P11638134174617533476.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398205.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398246.P17760257700956056221

`7*a(n-1)+3*a(n-2)-9*a(n-3)+10*a(n-4)` with `a(0)=1, a(1)=8, a(2)=57, a(3)=416`
-/

namespace A398246.P17760257700956056221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8, 57, 416] fun n a =>
  7 * a (n - 1) + 3 * a (n - 2) - 9 * a (n - 3) + 10 * a (n - 4)

end

end A398246.P17760257700956056221

noncomputable section

/-- A398246: Number of feedback vertex sets in the grid graph P_n X P_3.

Offset 0, canonical program `A398246.P17760257700956056221`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398246 (n : ℕ) : ℤ :=
  A398246.P17760257700956056221.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398246.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398247.P13795878478120909758

`ogf((1+3x-11x^2-x^3+14x^4-10x^5+2x^6-24x^7)/(1-13x-19x^2+90x^3-2x^4-94x^5+72x^6+8x^7+192x^8))`
-/

namespace A398247.P13795878478120909758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -11, -1, 14, -10, 2, -24] [1, -13, -19, 90, -2, -94, 72, 8, 192] n

end

end A398247.P13795878478120909758

noncomputable section

/-- A398247: Number of feedback vertex sets in the grid graph P_n X P_4.

Offset 0, canonical program `A398247.P13795878478120909758`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398247 (n : ℕ) : ℤ :=
  A398247.P13795878478120909758.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398247.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398262.P15848316115240564117

`16*a(n-1)-24*a(n-2)` with `a(0)=1, a(1)=4, a(2)=24`
-/

namespace A398262.P15848316115240564117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 24] fun n a =>
  16 * a (n - 1) - 24 * a (n - 2)

end

end A398262.P15848316115240564117

noncomputable section

/-- A398262: Number of indecomposable closed walks of length 2n along the edges of the 4-cube (hypercube Q_4, the tesseract) based at a vertex.

Offset 0, canonical program `A398262.P15848316115240564117`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398262 (n : ℕ) : ℤ :=
  A398262.P15848316115240564117.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398262.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398276.P3464083411562283250

`ogf((1-3x+22x^2+10x^3-42x^4-6x^5+15x^6-5x^7)/(1-6x-7x^2-40x^3-20x^4+24x^5+5x^6-10x^7+5x^8))`
-/

namespace A398276.P3464083411562283250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 22, 10, -42, -6, 15, -5] [1, -6, -7, -40, -20, 24, 5, -10, 5] n

end

end A398276.P3464083411562283250

noncomputable section

/-- A398276: Number of total dominating sets in the 3 X n king graph.

Offset 0, canonical program `A398276.P3464083411562283250`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398276 (n : ℕ) : ℤ :=
  A398276.P3464083411562283250.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398276.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398278.P6652421888883078610

`ogf((6-9x-3x^2+26x^3-42x^4+14x^5)/(1-7x+15x^2-6x^3-31x^4+73x^5-75x^6+36x^7-6x^8))`
-/

namespace A398278.P6652421888883078610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -9, -3, 26, -42, 14] [1, -7, 15, -6, -31, 73, -75, 36, -6] n

end

end A398278.P6652421888883078610

noncomputable section

/-- A398278: Number of (non-null) induced trees in the grid graph P_3 X P_n.

Offset 1, canonical program `A398278.P6652421888883078610`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398278 (n : ℕ) : ℤ :=
  A398278.P6652421888883078610.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398278.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398290.P3703426421171951846

`∑{#}[n, (3*#)!/#!^3*C(2*#, n-#)]`
-/

namespace A398290.P3703426421171951846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (3 * k) : ℚ) / (Nat.factorial k ^ 3 : ℚ) * (Nat.choose (2 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398290.P3703426421171951846

noncomputable section

/-- A398290: Diagonal of rational function 1/(1 - (1 + x*y*z)*(x + y) - z).

Offset 0, canonical program `A398290.P3703426421171951846`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398290 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398290.P3703426421171951846.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398290.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398291.P17716215388616559997

`∑{#}[n, (3*#)!/#!^3*C(4*#, n-#)]`
-/

namespace A398291.P17716215388616559997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (3 * k) : ℚ) / (Nat.factorial k ^ 3 : ℚ) * (Nat.choose (4 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398291.P17716215388616559997

noncomputable section

/-- A398291: Diagonal of rational function 1/(1 - (1 + x*y*z)*(x*(1 + x*y*z) + y + z)).

Offset 0, canonical program `A398291.P17716215388616559997`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398291 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398291.P17716215388616559997.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398291.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398292.P15633669753371944107

`∑{#}[n, (4*#)!/#!^4*C(#, n-#)]`
-/

namespace A398292.P15633669753371944107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (4 * k) : ℚ) / (Nat.factorial k ^ 4 : ℚ) * (Nat.choose k ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398292.P15633669753371944107

noncomputable section

/-- A398292: Diagonal of rational function 1/(1 - (x + y + z + w + x^2*y*z*w)).

Offset 0, canonical program `A398292.P15633669753371944107`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398292 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398292.P15633669753371944107.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398292.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398293.P16923908221111569380

`∑{#}[n, (4*#)!/#!^4*C(2*#, n-#)]`
-/

namespace A398293.P16923908221111569380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (4 * k) : ℚ) / (Nat.factorial k ^ 4 : ℚ) * (Nat.choose (2 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398293.P16923908221111569380

noncomputable section

/-- A398293: Diagonal of rational function 1/(1 - (1 + x*y*z*w)*(x + y) - z - w).

Offset 0, canonical program `A398293.P16923908221111569380`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398293 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398293.P16923908221111569380.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398293.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398294.P4558506374742796449

`∑{#}[n, (4*#)!/#!^4*C(3*#, n-#)]`
-/

namespace A398294.P4558506374742796449
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (4 * k) : ℚ) / (Nat.factorial k ^ 4 : ℚ) * (Nat.choose (3 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398294.P4558506374742796449

noncomputable section

/-- A398294: Diagonal of rational function 1/(1 - (1 + x*y*z*w)*(x + y + z) - w).

Offset 0, canonical program `A398294.P4558506374742796449`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398294 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398294.P4558506374742796449.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398294.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398295.P2541942171557627485

`∑{#}[n, (4*#)!/#!^4*C(4*#, n-#)]`
-/

namespace A398295.P2541942171557627485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (4 * k) : ℚ) / (Nat.factorial k ^ 4 : ℚ) * (Nat.choose (4 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398295.P2541942171557627485

noncomputable section

/-- A398295: Diagonal of rational function 1/(1 - (1 + x*y*z*w)*(x + y + z + w)).

Offset 0, canonical program `A398295.P2541942171557627485`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398295 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398295.P2541942171557627485.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398295.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398296.P12921204731299856871

`∑{#}[n, (4*#)!/#!^4*C(5*#, n-#)]`
-/

namespace A398296.P12921204731299856871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.factorial (4 * k) : ℚ) / (Nat.factorial k ^ 4 : ℚ) * (Nat.choose (5 * k) ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A398296.P12921204731299856871

noncomputable section

/-- A398296: Diagonal of rational function 1/(1 - (1 + x*y*z*w)*(x*(1 + x*y*z*w) + y + z + w)).

Offset 0, canonical program `A398296.P12921204731299856871`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398296 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398296.P12921204731299856871.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398296.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398300.P2858714858380498305

`2*ceil(sqrt(28*(n+1)-12))`
-/

namespace A398300.P2858714858380498305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈Real.sqrt ((28 * (n + 1) : ℤ) - 12 : ℝ)⌉

end

end A398300.P2858714858380498305

noncomputable section

/-- A398300: a(n) is the minimum possible sum of the numbers on all non-mine cells when n mines are placed on an infinite Minesweeper board (each non-mine cell's number is the count of mines among its up to 8 neighbors).

Offset 1, canonical program `A398300.P2858714858380498305`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398300 (n : ℕ) : ℤ :=
  A398300.P2858714858380498305.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398300.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398309.P7943178715840063505

`2*a(n-1)+2*a(n-2)` with `a(0)=1, a(1)=0, a(2)=3, a(3)=0`
-/

namespace A398309.P7943178715840063505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3, 0] fun n a =>
  2 * a (n - 1) + 2 * a (n - 2)

end

end A398309.P7943178715840063505

noncomputable section

/-- A398309: Number of indecomposable closed walks of length n on the Petersen graph based at a vertex.

Offset 0, canonical program `A398309.P7943178715840063505`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398309 (n : ℕ) : ℤ :=
  (A398309.P7943178715840063505.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398309.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398310.P8489695089946524381

`4*a(n-1)+5*a(n-2)-10*a(n-3)` with `a(0)=1, a(1)=0, a(2)=5, a(3)=10, a(4)=40`
-/

namespace A398310.P8489695089946524381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 5, 10, 40] fun n a =>
  4 * a (n - 1) + 5 * a (n - 2) - 10 * a (n - 3)

end

end A398310.P8489695089946524381

noncomputable section

/-- A398310: Number of indecomposable closed walks of length n on the regular icosahedron based at a vertex.

Offset 0, canonical program `A398310.P8489695089946524381`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398310 (n : ℕ) : ℤ :=
  A398310.P8489695089946524381.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398310.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398364.P12204821827431358305

`∑{#}[floor(n/7), C(2*#, #)*C(n-5*#, 2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398364.P12204821827431358305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 7⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (5 * k : ℤ)).toNat (2 * k)

end

end A398364.P12204821827431358305

noncomputable section

/-- A398364: a(n) = Sum_{k=0..floor(n/7)} binomial(2*k,k) * binomial(n-5*k,2*k).

Offset 0, canonical program `A398364.P12204821827431358305`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/7), C(2*#, #)*C(n-5*#, 2*#)]` (program `A398364.P12204821827431358305`, by `A398364.P12204821827431358305.correct`). Lean does not check the parsing of the name. -/
def A398364 (n : ℕ) : ℤ :=
  (A398364.P12204821827431358305.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/7), C(2*#, #)*C(n-5*#, 2*#)]` (program `A398364.P12204821827431358305`, by `A398364.P12204821827431358305.correct`). Lean does not check the parsing of the name. -/
def A398364.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398365.P10988356879286163353

`∑{#}[floor(n/8), C(2*#, #)*C(n-6*#, 2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398365.P10988356879286163353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 8⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (2 * k) k * Nat.choose ((n : ℤ) - (6 * k : ℤ)).toNat (2 * k)

end

end A398365.P10988356879286163353

noncomputable section

/-- A398365: a(n) = Sum_{k=0..floor(n/8)} binomial(2*k,k) * binomial(n-6*k,2*k).

Offset 0, canonical program `A398365.P10988356879286163353`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/8), C(2*#, #)*C(n-6*#, 2*#)]` (program `A398365.P10988356879286163353`, by `A398365.P10988356879286163353.correct`). Lean does not check the parsing of the name. -/
def A398365 (n : ℕ) : ℤ :=
  (A398365.P10988356879286163353.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/8), C(2*#, #)*C(n-6*#, 2*#)]` (program `A398365.P10988356879286163353`, by `A398365.P10988356879286163353.correct`). Lean does not check the parsing of the name. -/
def A398365.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398374.P7463169060514221778

`a(n-1)*(2*n-2^ceil(log2(n)))` with `a(0)=1`
-/

namespace A398374.P7463169060514221778
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * ((2 * n : ℚ) - (2 : ℚ) ^ (⌈Real.logb 2 (n : ℝ)⌉ : ℤ))

end

end A398374.P7463169060514221778

noncomputable section

/-- A398374: Number of permutations that give the maximum number of comparisons for sorting n elements by binary insertions.

Offset 0, canonical program `A398374.P7463169060514221778`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398374 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398374.P7463169060514221778.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398374.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398389.P1944970499955465081

`2*(lt[xor(n+1, n), n]+2)`
-/

namespace A398389.P1944970499955465081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2)

end

end A398389.P1944970499955465081

noncomputable section

/-- A398389: Even positive numbers m such that m - 2^k is composite for all k > 0 with 2^k < m.

Offset 1, canonical program `A398389.P1944970499955465081`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398389 (n : ℕ) : ℤ :=
  (A398389.P1944970499955465081.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398389.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398446.P5433720991172560056

`((n+3)*C(2*(n+3)-6, n)+4^n)/2`
-/

namespace A398446.P5433720991172560056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 3) * Nat.choose ((2 * (n + 3) : ℤ) - 6).toNat n + 4 ^ n : ℚ) / 2

end

end A398446.P5433720991172560056

noncomputable section

/-- A398446: Number of permutations of [n] avoiding the pattern 1324 with the maximum element n in position n-2.

Offset 3, canonical program `A398446.P5433720991172560056`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398446 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398446.P5433720991172560056.a (n - 3))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398446.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398477.P18378234332377890742

`row(n)^(row(n)-col(n))*(row(n)+col(n))!/((col(n)+1)!*row(n)!)`
-/

namespace A398477.P18378234332377890742
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (Nat.factorial (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n) : ℚ) / (Nat.factorial (SequenceMachineLib.triCol n + 1) * Nat.factorial (SequenceMachineLib.triRow n) : ℚ)

end

end A398477.P18378234332377890742

noncomputable section

/-- A398477: Triangle read by rows: T(n, k + 1) = T(n, k) * (n + k) / (n * (k + 1)) for k <= n, starting at T(n, 0) = n^n, (row recurrence).

Offset 0, canonical program `A398477.P18378234332377890742`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398477 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398477.P18378234332377890742.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398477.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398478.P169749878298613149

`∑{#}[n, C(n+#, #)*n^(n-#)/(#+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398478.P169749878298613149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + k) k : ℚ) * (n : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) / (k + 1 : ℚ)

end

end A398478.P169749878298613149

noncomputable section

/-- A398478: a(n) = Sum_{j=0..n} binomial(n + j, j) * n^(n - j) / (j + 1). Row sums of A398477.

Offset 0, canonical program `A398478.P169749878298613149`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398478 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398478.P169749878298613149.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398478.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398479.P8587661814025841451

`(2*n)^n*C(3*n, n)/(n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398479.P8587661814025841451
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n) ^ n * Nat.choose (3 * n) n : ℚ) / (n + 1 : ℚ)

end

end A398479.P8587661814025841451

noncomputable section

/-- A398479: a(n) = (2*n)^n * binomial(3*n, n) / (n + 1). Central terms of A398477.

Offset 0, canonical program `A398479.P8587661814025841451`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398479 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398479.P8587661814025841451.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398479.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398482.P3169545546200262174

`row(n)^col(n)*(1+row(n))^(row(n)-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398482.P3169545546200262174
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℚ) * (1 + SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A398482.P3169545546200262174

noncomputable section

/-- A398482: Triangle read by rows: T(n, k) = n^k * (1 + n)^(n - k).

Offset 0, canonical program `A398482.P3169545546200262174`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398482.anchor (n : ℕ) : (A398482 n : ℚ) = (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℚ) * (1 + SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)` in `Proof.A398.A398482`. -/
def A398482 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398482.P3169545546200262174.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398482.anchor (n : ℕ) : (A398482 n : ℚ) = (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℚ) * (1 + SequenceMachineLib.triRow n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)` in `Proof.A398.A398482`. -/
def A398482.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398483.P2015006628648364909

`row(n)^col(n)*(row(n)-1)^(row(n)-col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398483.P2015006628648364909
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℚ) * ((SequenceMachineLib.triRow n : ℤ) - 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)

end

end A398483.P2015006628648364909

noncomputable section

/-- A398483: Triangle read by rows: T(n, k) = n^k * (n - 1)^(n - k).

Offset 0, canonical program `A398483.P2015006628648364909`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398483.anchor (n : ℕ) : (A398483 n : ℚ) = (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℚ) * ((SequenceMachineLib.triRow n : ℤ) - 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)` in `Proof.A398.A398483`. -/
def A398483 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398483.P2015006628648364909.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398483.anchor (n : ℕ) : (A398483 n : ℚ) = (SequenceMachineLib.triRow n ^ SequenceMachineLib.triCol n : ℚ) * ((SequenceMachineLib.triRow n : ℤ) - 1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)` in `Proof.A398.A398483`. -/
def A398483.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398517.P12927652904470706771

`(4*n^3-3*n²+5*n+6)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398517.P12927652904470706771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (5 * n : ℤ) + 6 : ℚ) / 6

end

end A398517.P12927652904470706771

noncomputable section

/-- A398517: a(n) = (4*n^3-3*n^2+5*n+6)/6.

Offset 0, canonical program `A398517.P12927652904470706771`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398517.anchor (n : ℕ) : (A398517 n : ℚ) = ((4 * n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (5 * n : ℤ) + 6 : ℚ) / 6` in `Proof.A398.A398517`. -/
def A398517 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398517.P12927652904470706771.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398517.anchor (n : ℕ) : (A398517 n : ℚ) = ((4 * n ^ 3 : ℤ) - (3 * n ^ 2 : ℤ) + (5 * n : ℤ) + 6 : ℚ) / 6` in `Proof.A398.A398517`. -/
def A398517.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398535.P13248774024366701317

`(n+1)²*(n+2)²*((n+1)*(2*(n+1)*(9*(n+1)+13)+5)-1)/6`
-/

namespace A398535.P13248774024366701317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2 * (n + 2) ^ 2 : ℤ) * (((n + 1) * (2 * (n + 1) * (9 * (n + 1) + 13) + 5) : ℤ) - 1) : ℚ) / 6

end

end A398535.P13248774024366701317

noncomputable section

/-- A398535: a(n) is the trace of the product of two Hankel n X n matrices M_n and N_n whose M[i,j] generic elements are respectively (i+j)^2 and (i+j)^3.

Offset 1, canonical program `A398535.P13248774024366701317`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398535 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398535.P13248774024366701317.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398535.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398537.P15466782401860754690

`∑{#}[floor(n/2), C(n-#, #)*(n²+1)^(n-2*#)*n^(2*#)]`
-/

namespace A398537.P15466782401860754690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose ((n : ℤ) - (k : ℤ)).toNat k : ℚ) * (n ^ 2 + 1 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * (n ^ (2 * k) : ℚ)

end

end A398537.P15466782401860754690

noncomputable section

/-- A398537: a(n) is the permanent of the symmetric tridiagonal Toeplitz n X n matrix M_n where M_n(j,k) = n^2+1 for j = k, M_n(j,k) = n for abs(j-k) = 1, M_n(j,k) = 0 otherwise.

Offset 0, canonical program `A398537.P15466782401860754690`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398537 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398537.P15466782401860754690.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398537.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398538.P17523405333718738598

`ogf((1-x)/(1-2x-6x^3-9x^4))`
-/

namespace A398538.P17523405333718738598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -2, 0, -6, -9] n

end

end A398538.P17523405333718738598

noncomputable section

/-- A398538: Number of n-tuples (a_1, ..., a_n) in (Z/3Z)^n such that M(a_1)*M(a_2)*...*M(a_n) = -I, where M(a) = [a, -1; 1, 0].

Offset 2, canonical program `A398538.P17523405333718738598`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398538 (n : ℕ) : ℤ :=
  A398538.P17523405333718738598.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398538.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398565.P17286952794565849304

`3^(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398565.P17286952794565849304
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((2 ^ n : ℤ) - 1 : ℤ)

end

end A398565.P17286952794565849304

noncomputable section

/-- A398565: a(n) = 3^(2^n - 1).

Offset 0, canonical program `A398565.P17286952794565849304`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398565.anchor (n : ℕ) : (A398565 n : ℚ) = (3 : ℚ) ^ ((2 ^ n : ℤ) - 1 : ℤ)` in `Proof.A398.A398565`. -/
def A398565 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398565.P17286952794565849304.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398565.anchor (n : ℕ) : (A398565 n : ℚ) = (3 : ℚ) ^ ((2 ^ n : ℤ) - 1 : ℤ)` in `Proof.A398.A398565`. -/
def A398565.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398567.P6072055630550410281

`ogf((16+18x-80x^2-54x^3+44x^4+8x^5)/(1-4x-16x^2+6x^3+16x^4-4x^5-x^6))`
-/

namespace A398567.P6072055630550410281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [16, 18, -80, -54, 44, 8] [1, -4, -16, 6, 16, -4, -1] n

end

end A398567.P6072055630550410281

noncomputable section

/-- A398567: Number of perfect matchings in a 2n X 3 grid graph on the Klein bottle.

Offset 1, canonical program `A398567.P6072055630550410281`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398567 (n : ℕ) : ℤ :=
  A398567.P6072055630550410281.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398567.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398572.P11344328521649304380

`∑{e}[∏{p}[n+1, #*val(n+1, #)], #]`
-/

namespace A398572.P11344328521649304380
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p * SequenceMachineLib.valuation (n + 1) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A398572.P11344328521649304380

noncomputable section

/-- A398572: a(n) = A001222(A000026(n)).

Offset 1, canonical program `A398572.P11344328521649304380`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398572 (n : ℕ) : ℤ :=
  (A398572.P11344328521649304380.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398572.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398598.P6381082752986582752

`ogf((3+3x-2x^2)/(1-x-6x^2-2x^3+2x^4))`
-/

namespace A398598.P6381082752986582752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 3, -2] [1, -1, -6, -2, 2] n

end

end A398598.P6381082752986582752

noncomputable section

/-- A398598: a(n) is the number of distinct paths of length n which begin and end on an odd number on the graph shown in the comments.

Offset 0, canonical program `A398598.P6381082752986582752`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398598 (n : ℕ) : ℤ :=
  A398598.P6381082752986582752.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398598.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398651.P14364319991967368664

`ogf((x+x^2)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398651.P14364319991967368664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398651.P14364319991967368664

noncomputable section

/-- A398651: Lower (1, 1/2)-midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398651.P14364319991967368664`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398651 (n : ℕ) : ℤ :=
  A398651.P14364319991967368664.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398651.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398652.P13655693242827887489

`ogf((2x-2x^2+3x^3-x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398652.P13655693242827887489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -2, 3, -1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398652.P13655693242827887489

noncomputable section

/-- A398652: Upper (1, 1/2)-midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398652.P13655693242827887489`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398652 (n : ℕ) : ℤ :=
  A398652.P13655693242827887489.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398652.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398653.P2595663609050497356

`floor(n*(n+5)*(n+1)/9)`
-/

namespace A398653.P2595663609050497356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (n + 5) * (n + 1) : ℚ) / 9⌋

end

end A398653.P2595663609050497356

noncomputable section

/-- A398653: Lower (1, 1/3) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398653.P2595663609050497356`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398653 (n : ℕ) : ℤ :=
  A398653.P2595663609050497356.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398653.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398654.P9297025685428479340

`ogf((2x-3x^2+3x^3-x^5+2x^7-x^8)/(1-4x+6x^2-3x^3-3x^4+6x^5-3x^6-3x^7+6x^8-4x^9+x^10))`
-/

namespace A398654.P9297025685428479340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -3, 3, 0, -1, 0, 2, -1] [1, -4, 6, -3, -3, 6, -3, -3, 6, -4, 1] n

end

end A398654.P9297025685428479340

noncomputable section

/-- A398654: Upper (1, 1/3) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398654.P9297025685428479340`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398654 (n : ℕ) : ℤ :=
  A398654.P9297025685428479340.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398654.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398655.P8124781277220404593

`floor(n*(4*n+11)*(n+1)/18)`
-/

namespace A398655.P8124781277220404593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (4 * n + 11) * (n + 1) : ℚ) / 18⌋

end

end A398655.P8124781277220404593

noncomputable section

/-- A398655: Lower (1, 2/3) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398655.P8124781277220404593`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398655 (n : ℕ) : ℤ :=
  A398655.P8124781277220404593.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398655.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398656.P17373594211785006001

`ogf((2x-x^2+2x^4+x^5-3x^6+4x^7-x^8)/(1-4x+6x^2-3x^3-3x^4+6x^5-3x^6-3x^7+6x^8-4x^9+x^10))`
-/

namespace A398656.P17373594211785006001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1, 0, 2, 1, -3, 4, -1] [1, -4, 6, -3, -3, 6, -3, -3, 6, -4, 1] n

end

end A398656.P17373594211785006001

noncomputable section

/-- A398656: Upper (1, 2/3) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398656.P17373594211785006001`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398656 (n : ℕ) : ℤ :=
  A398656.P17373594211785006001.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398656.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398657.P11033118333621103953

`floor(n*(2*n+3)*(n+1)/4)`
-/

namespace A398657.P11033118333621103953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (2 * n + 3) * (n + 1) : ℚ) / 4⌋

end

end A398657.P11033118333621103953

noncomputable section

/-- A398657: Lower (1, 3/2) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398657.P11033118333621103953`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398657 (n : ℕ) : ℤ :=
  A398657.P11033118333621103953.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398657.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398658.P13562798668411493310

`ogf((3x-x^2+4x^3)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398658.P13562798668411493310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -1, 4] [1, -4, 7, -8, 7, -4, 1] n

end

end A398658.P13562798668411493310

noncomputable section

/-- A398658: Upper (1, 3/2) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398658.P13562798668411493310`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398658 (n : ℕ) : ℤ :=
  A398658.P13562798668411493310.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398658.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398659.P4226284256805737103

`floor(n*(4*n+7)*(n+1)/10)`
-/

namespace A398659.P4226284256805737103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (4 * n + 7) * (n + 1) : ℚ) / 10⌋

end

end A398659.P4226284256805737103

noncomputable section

/-- A398659: Lower (1, 6/5) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398659.P4226284256805737103`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398659 (n : ℕ) : ℤ :=
  A398659.P4226284256805737103.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398659.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398660.P9653228228003721502

`ogf((3x+5x^3+x^4+3x^5)/(1-3x+3x^2-x^3-x^5+3x^6-3x^7+x^8))`
-/

namespace A398660.P9653228228003721502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 0, 5, 1, 3] [1, -3, 3, -1, 0, -1, 3, -3, 1] n

end

end A398660.P9653228228003721502

noncomputable section

/-- A398660: Upper (1, 6/5) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398660.P9653228228003721502`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398660 (n : ℕ) : ℤ :=
  A398660.P9653228228003721502.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398660.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398661.P16912725788563947793

`ogf((x+2x^2+x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398661.P16912725788563947793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 0, 1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398661.P16912725788563947793

noncomputable section

/-- A398661: Lower (1/2, 1) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398661.P16912725788563947793`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398661 (n : ℕ) : ℤ :=
  A398661.P16912725788563947793.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398661.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398662.P13931983562056736578

`ogf((2x-x^2+3x^3)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398662.P13931983562056736578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -1, 3] [1, -4, 7, -8, 7, -4, 1] n

end

end A398662.P13931983562056736578

noncomputable section

/-- A398662: Upper (1/2, 1) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398662.P13931983562056736578`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398662 (n : ℕ) : ℤ :=
  A398662.P13931983562056736578.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398662.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398663.P17264390302320175591

`ogf((2x+x^2+x^3)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398663.P17264390302320175591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398663.P17264390302320175591

noncomputable section

/-- A398663: Lower (3/2, 1) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398663.P17264390302320175591`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398663 (n : ℕ) : ℤ :=
  A398663.P17264390302320175591.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398663.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398664.P2738383818631677079

`ogf((3x-2x^2+4x^3-x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398664.P2738383818631677079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -2, 4, -1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398664.P2738383818631677079

noncomputable section

/-- A398664: Upper (3/2, 1) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398664.P2738383818631677079`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398664 (n : ℕ) : ℤ :=
  A398664.P2738383818631677079.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398664.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398665.P7646033834998085422

`ogf((2x+3x^2+x^3+2x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398665.P7646033834998085422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, 1, 2] [1, -4, 7, -8, 7, -4, 1] n

end

end A398665.P7646033834998085422

noncomputable section

/-- A398665: Lower (1/2, 2) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398665.P7646033834998085422`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398665 (n : ℕ) : ℤ :=
  A398665.P7646033834998085422.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398665.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398666.P15891971154703768520

`ogf((3x+4x^3+x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398666.P15891971154703768520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 0, 4, 1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398666.P15891971154703768520

noncomputable section

/-- A398666: Upper (1/2, 2) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398666.P15891971154703768520`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398666 (n : ℕ) : ℤ :=
  A398666.P15891971154703768520.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398666.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398671.P16553492494587973019

`∑[∏{p}[n+1, and(2, #)/2]]`
-/

namespace A398671.P16553492494587973019
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.land 2 p : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A398671.P16553492494587973019

noncomputable section

/-- A398671: a(n) is the number of positive integers <= n with no prime factors of form 4*k+1.

Offset 1, canonical program `A398671.P16553492494587973019`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398671 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398671.P16553492494587973019.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398671.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398672.P12986523527898557867

`ogf((1+x-29x^2+3x^3)/(1-15x+15x^2-x^3))`
-/

namespace A398672.P12986523527898557867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -29, 3] [1, -15, 15, -1] n

end

end A398672.P12986523527898557867

noncomputable section

/-- A398672: Number of domino tilings (perfect matchings) of the 4 X 2n grid graph embedded on the Klein bottle.

Offset 0, canonical program `A398672.P12986523527898557867`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398672 (n : ℕ) : ℤ :=
  A398672.P12986523527898557867.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398672.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398678.P17468635417467204317

`ogf((1+3x-7x^2+7x^4-3x^5-x^6)/(1-15x^2+32x^4-15x^6+x^8))`
-/

namespace A398678.P17468635417467204317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -7, 0, 7, -3, -1] [1, 0, -15, 0, 32, 0, -15, 0, 1] n

end

end A398678.P17468635417467204317

noncomputable section

/-- A398678: Number of spanning trees of the 3 X n grid graph that are invariant under reflection in the vertical axis.

Offset 1, canonical program `A398678.P17468635417467204317`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398678 (n : ℕ) : ℤ :=
  A398678.P17468635417467204317.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398678.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398679.P3681087345552598065

`ogf((1+3x-3x^2-10x^3-3x^4+3x^5+x^6)/(1-15x^2+32x^4-15x^6+x^8))`
-/

namespace A398679.P3681087345552598065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -3, -10, -3, 3, 1] [1, 0, -15, 0, 32, 0, -15, 0, 1] n

end

end A398679.P3681087345552598065

noncomputable section

/-- A398679: Number of spanning trees of the 3 X n grid graph that are invariant under rotation by 180 degrees.

Offset 1, canonical program `A398679.P3681087345552598065`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398679 (n : ℕ) : ℤ :=
  A398679.P3681087345552598065.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398679.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398696.P11525538983804807962

`floor(3*11^n/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398696.P11525538983804807962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * 11 ^ n : ℚ) / 4⌋

end

end A398696.P11525538983804807962

noncomputable section

/-- A398696: a(n) = floor(3*11^n/4).

Offset 0, canonical program `A398696.P11525538983804807962`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(3*11^n/4)` (program `A398696.P11525538983804807962`, by `A398696.P11525538983804807962.correct`). Lean does not check the parsing of the name. -/
def A398696 (n : ℕ) : ℤ :=
  A398696.P11525538983804807962.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(3*11^n/4)` (program `A398696.P11525538983804807962`, by `A398696.P11525538983804807962.correct`). Lean does not check the parsing of the name. -/
def A398696.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398697.P16552437538001656140

`floor(11^n/4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398697.P16552437538001656140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(11 ^ n : ℚ) / 4⌋

end

end A398697.P16552437538001656140

noncomputable section

/-- A398697: a(n) = floor(11^n/4).

Offset 0, canonical program `A398697.P16552437538001656140`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(11^n/4)` (program `A398697.P16552437538001656140`, by `A398697.P16552437538001656140.correct`). Lean does not check the parsing of the name. -/
def A398697 (n : ℕ) : ℤ :=
  A398697.P16552437538001656140.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(11^n/4)` (program `A398697.P16552437538001656140`, by `A398697.P16552437538001656140.correct`). Lean does not check the parsing of the name. -/
def A398697.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398727.P4140299455966748439

`ogf((3x+4x^2+2x^3+3x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398727.P4140299455966748439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 4, 2, 3] [1, -4, 7, -8, 7, -4, 1] n

end

end A398727.P4140299455966748439

noncomputable section

/-- A398727: Lower (1/2, 3) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398727.P4140299455966748439`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398727 (n : ℕ) : ℤ :=
  A398727.P4140299455966748439.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398727.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398728.P18424042664954230036

`ogf((4x+x^2+5x^3+2x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398728.P18424042664954230036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 1, 5, 2] [1, -4, 7, -8, 7, -4, 1] n

end

end A398728.P18424042664954230036

noncomputable section

/-- A398728: Upper (1/2, 3) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398728.P18424042664954230036`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398728 (n : ℕ) : ℤ :=
  A398728.P18424042664954230036.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398728.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398729.P9295084079733988642

`floor(n*(n+1)*(2*n-5)/12)`
-/

namespace A398729.P9295084079733988642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n * (n + 1) : ℤ) * ((2 * n : ℤ) - 5) : ℚ) / 12⌋

end

end A398729.P9295084079733988642

noncomputable section

/-- A398729: Lower (-1, 1/2) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398729.P9295084079733988642`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398729 (n : ℕ) : ℤ :=
  A398729.P9295084079733988642.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398729.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398730.P14531345402756718380

`ogf((x^3+x^4)/(1-4x+7x^2-8x^3+7x^4-4x^5+x^6))`
-/

namespace A398730.P14531345402756718380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1, 1] [1, -4, 7, -8, 7, -4, 1] n

end

end A398730.P14531345402756718380

noncomputable section

/-- A398730: Upper (-1, 1/2) midsequence of triangular numbers (A000217) and tetrahedral numbers (A000330); see Comments.

Offset 0, canonical program `A398730.P14531345402756718380`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398730 (n : ℕ) : ℤ :=
  A398730.P14531345402756718380.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398730.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398790.P7603610696032174352

`ogf((1+x+x^2)/(1-x-2x^2-2x^3-x^4))`
-/

namespace A398790.P7603610696032174352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1] [1, -1, -2, -2, -1] n

end

end A398790.P7603610696032174352

noncomputable section

/-- A398790: Number of ways to tile a 1 X n strip using tiles of length 1 or 2, each tile colored red or blue, such that no two red tiles are adjacent.

Offset 0, canonical program `A398790.P7603610696032174352`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398790 (n : ℕ) : ℤ :=
  A398790.P7603610696032174352.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398790.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398807.P1294699922700618276

`∑{#}[n, 4^#*C(#+2, 2)*C(5*n+7, n-#)]`
-/

namespace A398807.P1294699922700618276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (k + 2) 2 * Nat.choose (5 * n + 7) ((n : ℤ) - (k : ℤ)).toNat

end

end A398807.P1294699922700618276

noncomputable section

/-- A398807: Expansion of (Sum_{k>=0} binomial(5*k+1,k) * x^k)^4.

Offset 0, canonical program `A398807.P1294699922700618276`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398807 (n : ℕ) : ℤ :=
  (A398807.P1294699922700618276.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398807.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398811.P934446363900781508

`ogf((1-4x-2x^2-x^3)/(1-5x-5x^2))`
-/

namespace A398811.P934446363900781508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, -2, -1] [1, -5, -5] n

end

end A398811.P934446363900781508

noncomputable section

/-- A398811: a(n) is the number of tilings of a 10 X 5n rectangle into Y-pentominoes (no reflections, only rotations).

Offset 0, canonical program `A398811.P934446363900781508`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398811 (n : ℕ) : ℤ :=
  A398811.P934446363900781508.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398811.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398827.P8300964796558680602

`ogf(1/(1-3x-4x^2-4x^3))`
-/

namespace A398827.P8300964796558680602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -3, -4, -4] n

end

end A398827.P8300964796558680602

noncomputable section

/-- A398827: a(n) is the number of tilings of a 9 X 10n rectangle into L-pentominoes (no reflections, only rotations).

Offset 0, canonical program `A398827.P8300964796558680602`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398827 (n : ℕ) : ℤ :=
  A398827.P8300964796558680602.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398827.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398833.P3872639580255898512

`ogf(1/(1-x^2-x^5-x^10))`
-/

namespace A398833.P3872639580255898512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -1, 0, 0, -1, 0, 0, 0, 0, -1] n

end

end A398833.P3872639580255898512

noncomputable section

/-- A398833: a(n) is the number of tilings of a 10 X n rectangle into L-pentominoes (no reflections, only rotations).

Offset 0, canonical program `A398833.P3872639580255898512`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398833 (n : ℕ) : ℤ :=
  A398833.P3872639580255898512.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398833.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398836.P16886983851941829356

`floor(n*(9*n+1)/6)`
-/

namespace A398836.P16886983851941829356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (9 * n + 1) : ℚ) / 6⌋

end

end A398836.P16886983851941829356

noncomputable section

/-- A398836: Lower (1, 2/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398836.P16886983851941829356`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398836 (n : ℕ) : ℤ :=
  A398836.P16886983851941829356.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398836.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398837.P12955740837584096552

`ceil(n*(9*n+1)/6)`
-/

namespace A398837.P12955740837584096552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (9 * n + 1) : ℚ) / 6⌉

end

end A398837.P12955740837584096552

noncomputable section

/-- A398837: Upper (1, 2/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398837.P12955740837584096552`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398837 (n : ℕ) : ℤ :=
  A398837.P12955740837584096552.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398837.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398838.P10276710094283728770

`ogf((2x+5x^2+6x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398838.P10276710094283728770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 5, 6, 2] [1, -2, 1, -1, 2, -1] n

end

end A398838.P10276710094283728770

noncomputable section

/-- A398838: Lower (1, 4/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398838.P10276710094283728770`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398838 (n : ℕ) : ℤ :=
  A398838.P10276710094283728770.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398838.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398839.P16974092594332849696

`ceil(n*(15*n-1)/6)`
-/

namespace A398839.P16974092594332849696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) * ((15 * n : ℤ) - 1) : ℚ) / 6⌉

end

end A398839.P16974092594332849696

noncomputable section

/-- A398839: Upper (1, 4/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398839.P16974092594332849696`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398839 (n : ℕ) : ℤ :=
  A398839.P16974092594332849696.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398839.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398840.P593991936963180517

`floor(n*(11*n-1)/4)`
-/

namespace A398840.P593991936963180517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * ((11 * n : ℤ) - 1) : ℚ) / 4⌋

end

end A398840.P593991936963180517

noncomputable section

/-- A398840: Lower (1, 3/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398840.P593991936963180517`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398840 (n : ℕ) : ℤ :=
  A398840.P593991936963180517.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398840.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398841.P13552911479898040379

`ogf((3x+2x^2+3x^3+3x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A398841.P13552911479898040379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 2, 3, 3] [1, -3, 4, -4, 3, -1] n

end

end A398841.P13552911479898040379

noncomputable section

/-- A398841: Upper (1, 3/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398841.P13552911479898040379`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398841 (n : ℕ) : ℤ :=
  A398841.P13552911479898040379.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398841.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398842.P947199534998649314

`floor(n*(5*n-7)/4)`
-/

namespace A398842.P947199534998649314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * ((5 * n : ℤ) - 7) : ℚ) / 4⌋

end

end A398842.P947199534998649314

noncomputable section

/-- A398842: Lower (-2, 3/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398842.P947199534998649314`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398842 (n : ℕ) : ℤ :=
  A398842.P947199534998649314.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398842.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398843.P9440608218935463149

`ogf((2x^2+3x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A398843.P9440608218935463149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 0, 3] [1, -3, 4, -4, 3, -1] n

end

end A398843.P9440608218935463149

noncomputable section

/-- A398843: Upper (-2, 3/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398843.P9440608218935463149`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398843 (n : ℕ) : ℤ :=
  A398843.P9440608218935463149.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398843.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398845.P2931905076541296090

`ceil(n*(9*n+1)/12)`
-/

namespace A398845.P2931905076541296090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (9 * n + 1) : ℚ) / 12⌉

end

end A398845.P2931905076541296090

noncomputable section

/-- A398845: Upper (1/2, 1/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398845.P2931905076541296090`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398845 (n : ℕ) : ℤ :=
  A398845.P2931905076541296090.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398845.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398846.P1935067902238574170

`floor(n*(11*n-1)/12)`
-/

namespace A398846.P1935067902238574170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * ((11 * n : ℤ) - 1) : ℚ) / 12⌋

end

end A398846.P1935067902238574170

noncomputable section

/-- A398846: Lower (1/3, 1/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398846.P1935067902238574170`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398846 (n : ℕ) : ℤ :=
  A398846.P1935067902238574170.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398846.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398847.P13207648458492473620

`ceil(n*(11*n-1)/12)`
-/

namespace A398847.P13207648458492473620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) * ((11 * n : ℤ) - 1) : ℚ) / 12⌉

end

end A398847.P13207648458492473620

noncomputable section

/-- A398847: Upper (1/3, 1/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398847.P13207648458492473620`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398847 (n : ℕ) : ℤ :=
  A398847.P13207648458492473620.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398847.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398848.P7723143824585085884

`floor(n*(7*n-5)/12)`
-/

namespace A398848.P7723143824585085884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * ((7 * n : ℤ) - 5) : ℚ) / 12⌋

end

end A398848.P7723143824585085884

noncomputable section

/-- A398848: Lower (-1/3, 1/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398848.P7723143824585085884`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398848 (n : ℕ) : ℤ :=
  A398848.P7723143824585085884.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398848.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398849.P14506068353715613907

`ceil(n*(7*n-5)/12)`
-/

namespace A398849.P14506068353715613907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) * ((7 * n : ℤ) - 5) : ℚ) / 12⌉

end

end A398849.P14506068353715613907

noncomputable section

/-- A398849: Upper (-1/3, 1/2)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398849.P14506068353715613907`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398849 (n : ℕ) : ℤ :=
  A398849.P14506068353715613907.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398849.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398850.P17257807161531620763

`floor(n*(3*n-5)/12)`
-/

namespace A398850.P17257807161531620763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * ((3 * n : ℤ) - 5) : ℚ) / 12⌋

end

end A398850.P17257807161531620763

noncomputable section

/-- A398850: Lower (-1/2, 1/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398850.P17257807161531620763`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398850 (n : ℕ) : ℤ :=
  A398850.P17257807161531620763.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398850.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398851.P11411991319222860138

`ogf((x^2-x^3+2x^4-x^5+x^6-x^7+x^8+x^10)/(1-2x+x^2-x^3+2x^4-x^5+x^6-2x^7+x^8-x^9+2x^10-x^11))`
-/

namespace A398851.P11411991319222860138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -1, 2, -1, 1, -1, 1, 0, 1] [1, -2, 1, -1, 2, -1, 1, -2, 1, -1, 2, -1] n

end

end A398851.P11411991319222860138

noncomputable section

/-- A398851: Upper (-1/2, 1/3)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398851.P11411991319222860138`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398851 (n : ℕ) : ℤ :=
  A398851.P11411991319222860138.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398851.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398852.P6501527431990106096

`ogf((x+3x^2+x^3+2x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A398852.P6501527431990106096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 3, 1, 2] [1, -3, 4, -4, 3, -1] n

end

end A398852.P6501527431990106096

noncomputable section

/-- A398852: Lower (1/2, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398852.P6501527431990106096`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398852 (n : ℕ) : ℤ :=
  A398852.P6501527431990106096.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398852.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398853.P9826183201726399414

`ogf((2x+x^2+2x^3+2x^4)/(1-3x+4x^2-4x^3+3x^4-x^5))`
-/

namespace A398853.P9826183201726399414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 1, 2, 2] [1, -3, 4, -4, 3, -1] n

end

end A398853.P9826183201726399414

noncomputable section

/-- A398853: Upper (1/2, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398853.P9826183201726399414`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398853 (n : ℕ) : ℤ :=
  A398853.P9826183201726399414.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398853.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398854.P11164294614401889234

`ogf((x+4x^2+3x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398854.P11164294614401889234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 3, 2] [1, -2, 1, -1, 2, -1] n

end

end A398854.P11164294614401889234

noncomputable section

/-- A398854: Lower (1/3, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398854.P11164294614401889234`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398854 (n : ℕ) : ℤ :=
  A398854.P11164294614401889234.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398854.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398855.P4235946344407734571

`ogf((2x+2x^2+4x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398855.P4235946344407734571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 2, 4, 2] [1, -2, 1, -1, 2, -1] n

end

end A398855.P4235946344407734571

noncomputable section

/-- A398855: Upper (1/3, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398855.P4235946344407734571`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398855 (n : ℕ) : ℤ :=
  A398855.P4235946344407734571.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398855.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398856.P13260625199673236660

`ogf((x+5x^2+3x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398856.P13260625199673236660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 3, 2] [1, -2, 1, -1, 2, -1] n

end

end A398856.P13260625199673236660

noncomputable section

/-- A398856: Lower (2/3, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398856.P13260625199673236660`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398856 (n : ℕ) : ℤ :=
  A398856.P13260625199673236660.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398856.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398857.P16620617964778608233

`ogf((2x+3x^2+4x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398857.P16620617964778608233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, 4, 2] [1, -2, 1, -1, 2, -1] n

end

end A398857.P16620617964778608233

noncomputable section

/-- A398857: Upper (2/3, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398857.P16620617964778608233`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398857 (n : ℕ) : ℤ :=
  A398857.P16620617964778608233.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398857.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398858.P16912354617135748286

`ogf((2x+5x^2+4x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398858.P16912354617135748286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 5, 4, 2] [1, -2, 1, -1, 2, -1] n

end

end A398858.P16912354617135748286

noncomputable section

/-- A398858: Lower (4/3, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398858.P16912354617135748286`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398858 (n : ℕ) : ℤ :=
  A398858.P16912354617135748286.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398858.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398859.P10386935408754022732

`ogf((3x+3x^2+5x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398859.P10386935408754022732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 3, 5, 2] [1, -2, 1, -1, 2, -1] n

end

end A398859.P10386935408754022732

noncomputable section

/-- A398859: Upper (4/3, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398859.P10386935408754022732`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398859 (n : ℕ) : ℤ :=
  A398859.P10386935408754022732.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398859.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398860.P9237099235835428353

`floor(n*(9*n+1)/4)`
-/

namespace A398860.P9237099235835428353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n * (9 * n + 1) : ℚ) / 4⌋

end

end A398860.P9237099235835428353

noncomputable section

/-- A398860: Lower (3/2, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398860.P9237099235835428353`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398860 (n : ℕ) : ℤ :=
  A398860.P9237099235835428353.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398860.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398861.P9512027551121797084

`ceil(n*(9*n+1)/4)`
-/

namespace A398861.P9512027551121797084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n * (9 * n + 1) : ℚ) / 4⌉

end

end A398861.P9512027551121797084

noncomputable section

/-- A398861: Upper (3/2, 1)-midsequence of triangular numbers (A000217) and pentagonal numbers (A000326); see Comments.

Offset 0, canonical program `A398861.P9512027551121797084`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398861 (n : ℕ) : ℤ :=
  A398861.P9512027551121797084.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398861.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398862.P2537381618111854366

`ogf((38x-4x^2+14x^3)/(1-2x+2x^3-x^4))`
-/

namespace A398862.P2537381618111854366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 38, -4, 14] [1, -2, 0, 2, -1] n

end

end A398862.P2537381618111854366

noncomputable section

/-- A398862: Number of points with even coordinate sum in the cube [-n,n]^3 having an odd number of lattice neighbors inside the cube.

Offset 1, canonical program `A398862.P2537381618111854366`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398862 (n : ℕ) : ℤ :=
  A398862.P2537381618111854366.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398862.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398865.P16826196749550718768

`ogf((1-3x-x^2-x^3)/(1-6x+6x^2-9x^3+8x^4+3x^5+x^6))`
-/

namespace A398865.P16826196749550718768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -1, -1] [1, -6, 6, -9, 8, 3, 1] n

end

end A398865.P16826196749550718768

noncomputable section

/-- A398865: a(n) is the number of tilings of a 9 X 10n rectangle into P-pentominoes (no reflections, only rotations).

Offset 0, canonical program `A398865.P16826196749550718768`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398865 (n : ℕ) : ℤ :=
  A398865.P16826196749550718768.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398865.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398870.P5829513920652044191

`ogf((1-4x+6x^2-4x^3+x^4)/(1-7x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A398870.P5829513920652044191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6, -4, 1] [1, -7, 10, -10, 5, -1] n

end

end A398870.P5829513920652044191

noncomputable section

/-- A398870: a(n) is the number of tilings of a 6 X 5n rectangle into I-pentominoes.

Offset 0, canonical program `A398870.P5829513920652044191`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398870 (n : ℕ) : ℤ :=
  A398870.P5829513920652044191.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398870.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398879.P15397691951741920242

`ogf((1-4x+6x^2-4x^3+x^4)/(1-10x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A398879.P15397691951741920242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6, -4, 1] [1, -10, 10, -10, 5, -1] n

end

end A398879.P15397691951741920242

noncomputable section

/-- A398879: a(n) is the number of tilings of a 9 X 5n rectangle into I-pentominoes.

Offset 0, canonical program `A398879.P15397691951741920242`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398879 (n : ℕ) : ℤ :=
  A398879.P15397691951741920242.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398879.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398884.P3834788570171898934

`(row(n)-col(n))*col(n)^(row(n)-col(n))+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398884.P3834788570171898934
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) * (SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) + 1

end

end A398884.P3834788570171898934

noncomputable section

/-- A398884: Array read by ascending antidiagonals: A(n,k) = n*k^n + 1, with k >= 0.

Offset 0, canonical program `A398884.P3834788570171898934`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398884.anchor (n : ℕ) : (A398884 n : ℚ) = ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) * (SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) + 1` in `Proof.A398.A398884`. -/
def A398884 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398884.P3834788570171898934.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A398884.anchor (n : ℕ) : (A398884 n : ℚ) = ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) * (SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) + 1` in `Proof.A398.A398884`. -/
def A398884.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398885.P2800503761175022589

`∑{#}[n, 1+#^(n-#)*(n-#)]`
-/

namespace A398885.P2800503761175022589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 + (k : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * ((n : ℤ) - (k : ℤ) : ℚ))

end

end A398885.P2800503761175022589

noncomputable section

/-- A398885: Antidiagonal sums of the array A398884.

Offset 0, canonical program `A398885.P2800503761175022589`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398885 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398885.P2800503761175022589.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398885.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398906.P17973633364108849055

`ogf((1+x+2x^2+x^3+x^4-x^5+2x^6-x^7)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A398906.P17973633364108849055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 1, 1, -1, 2, -1] [1, -2, 1, -1, 2, -1] n

end

end A398906.P17973633364108849055

noncomputable section

/-- A398906: Maximum number of painted tiles in a hexagonal grid of side length n+1 such that no two painted tiles touch and all unpainted tiles form a contiguous area.

Offset 0, canonical program `A398906.P17973633364108849055`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398906 (n : ℕ) : ℤ :=
  A398906.P17973633364108849055.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398906.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398914.P15143735534167947314

`n*(n+2)*C(2*n+1, n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398914.P15143735534167947314
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2) * Nat.choose (2 * n + 1) (n + 1)

end

end A398914.P15143735534167947314

noncomputable section

/-- A398914: a(n) = n * (n + 2) * binomial(2*n + 1, n + 1).

Offset 0, canonical program `A398914.P15143735534167947314`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+2)*C(2*n+1, n+1)` (program `A398914.P15143735534167947314`, by `A398914.P15143735534167947314.correct`). Lean does not check the parsing of the name. -/
def A398914 (n : ℕ) : ℤ :=
  (A398914.P15143735534167947314.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+2)*C(2*n+1, n+1)` (program `A398914.P15143735534167947314`, by `A398914.P15143735534167947314.correct`). Lean does not check the parsing of the name. -/
def A398914.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A398929.P15101211080941894914

`ogf((2+2x+3x^2+x^3)/(1-x^2-x^3+x^5))`
-/

namespace A398929.P15101211080941894914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 2, 3, 1] [1, 0, -1, -1, 0, 1] n

end

end A398929.P15101211080941894914

noncomputable section

/-- A398929: Number of sets R(k) that contain n, where R(k) is the set of k consecutive integers centered at k (excluding k if k is even, including k if k is odd).

Offset 1, canonical program `A398929.P15101211080941894914`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398929 (n : ℕ) : ℤ :=
  A398929.P15101211080941894914.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398929.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A398933.P3581238121888898672

`∑[∑[xor(2, a(n-3))]]` with `a(0)=2, a(1)=0, a(2)=3`
-/

namespace A398933.P3581238121888898672
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [2, 0, 3] fun n f2 =>
  Nat.xor 2 (f2 (n - 3))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A398933.P3581238121888898672

noncomputable section

/-- A398933: Partial sums of A398929.

Offset 1, canonical program `A398933.P3581238121888898672`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398933 (n : ℕ) : ℤ :=
  (A398933.P3581238121888898672.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A398933.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A398985.P578659765086379523

`(n+1)*C((n+1)*(n+2), n+1)/(2*((n+1)²+n+1-1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A398985.P578659765086379523
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * Nat.choose ((n + 1) * (n + 2)) (n + 1) : ℚ) / (2 * (((n + 1) ^ 2 + (n + 1) : ℤ) - 1) : ℚ)

end

end A398985.P578659765086379523

noncomputable section

/-- A398985: a(n) = n*binomial(n*(n+1), n)/(2*(n^2 + n - 1)).

Offset 1, canonical program `A398985.P578659765086379523`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398985 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A398985.P578659765086379523.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A398985.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399018.P4841991023451713736

`ogf((6+42x+54x^2+78x^3+12x^4)/(1-3x^2+3x^4-x^6))`
-/

namespace A399018.P4841991023451713736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 42, 54, 78, 12] [1, 0, -3, 0, 3, 0, -1] n

end

end A399018.P4841991023451713736

noncomputable section

/-- A399018: Number of solid unit triangles in the hexagonal cross-section of the first iteration of the generalized Menger sponge with subdivision 2n+1, cut through the center perpendicular to a space diagonal.

Offset 0, canonical program `A399018.P4841991023451713736`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399018 (n : ℕ) : ℤ :=
  A399018.P4841991023451713736.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399018.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399019.P10843594979958510368

`ogf((12x+78x^2+54x^3+42x^4+6x^5)/(1-3x^2+3x^4-x^6))`
-/

namespace A399019.P10843594979958510368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 78, 54, 42, 6] [1, 0, -3, 0, 3, 0, -1] n

end

end A399019.P10843594979958510368

noncomputable section

/-- A399019: Number of empty unit triangles in the hexagonal cross-section of the first iteration of the generalized Menger sponge with subdivision 2n+1, cut through the center perpendicular to a space diagonal.

Offset 0, canonical program `A399019.P10843594979958510368`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399019 (n : ℕ) : ℤ :=
  A399019.P10843594979958510368.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399019.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399025.P5372413828234583892

`∑[∑[ceil((n/2)²)]]`
-/

namespace A399025.P5372413828234583892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℚ) / 2) ^ 2⌉

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A399025.P5372413828234583892

noncomputable section

/-- A399025: a(n) is the number of inequivalent ways of choosing 4 points on an n X n grid that form a square up to rotations.

Offset 1, canonical program `A399025.P5372413828234583892`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A399025 (n : ℕ) : ℤ :=
  A399025.P5372413828234583892.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A399025.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A399040.P4362929268690130338

`ogf((3-7x)/(1-8x+16x^2))`
-/

namespace A399040.P4362929268690130338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -7] [1, -8, 16] n

end

end A399040.P4362929268690130338

noncomputable section

/-- A399040: Total number of connected components in all induced subgraphs of the n-ladder graph.

Offset 1, canonical program `A399040.P4362929268690130338`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399040 (n : ℕ) : ℤ :=
  A399040.P4362929268690130338.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399040.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399041.P15010380011353425428

`ogf((8-48x+41x^2)/(1-17x+80x^2-64x^3))`
-/

namespace A399041.P15010380011353425428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -48, 41] [1, -17, 80, -64] n

end

end A399041.P15010380011353425428

noncomputable section

/-- A399041: Total number of connected components in all induced subgraphs of the 3 X n grid graph.

Offset 1, canonical program `A399041.P15010380011353425428`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399041 (n : ℕ) : ℤ :=
  A399041.P15010380011353425428.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399041.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399045.P5360054208156754306

`4^n+3^n-2*2^n`
-/

namespace A399045.P5360054208156754306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n + 3 ^ n : ℤ) - (2 * 2 ^ n : ℤ)

end

end A399045.P5360054208156754306

noncomputable section

/-- A399045: Total number of connected components in all induced subgraphs of the n X 2 rook graph.

Offset 0, canonical program `A399045.P5360054208156754306`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399045 (n : ℕ) : ℤ :=
  A399045.P5360054208156754306.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399045.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399046.P10866800930197794789

`8^n+3*5^n-4*4^n`
-/

namespace A399046.P10866800930197794789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 ^ n + 3 * 5 ^ n : ℤ) - (4 * 4 ^ n : ℤ)

end

end A399046.P10866800930197794789

noncomputable section

/-- A399046: Total number of connected components in all induced subgraphs of the n X 3 rook graph.

Offset 0, canonical program `A399046.P10866800930197794789`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399046 (n : ℕ) : ℤ :=
  A399046.P10866800930197794789.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399046.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399110.P15232046065306847275

`∑{#}[n, (-1)^(n-#)*#^#*(2*n)!/((n-#)!*#!*n!)]`
-/

namespace A399110.P15232046065306847275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (k ^ k : ℚ) * (Nat.factorial (2 * n) : ℚ) / (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat * Nat.factorial k * Nat.factorial n : ℚ)

end

end A399110.P15232046065306847275

noncomputable section

/-- A399110: Number of endofunctions on [2n] with exactly n isolated fixed points.

Offset 0, canonical program `A399110.P15232046065306847275`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399110 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399110.P15232046065306847275.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399110.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399164.P4069160883750986696

`ogf((1-3x-3x^2+2x^3)/(1-4x-2x^2+4x^3-x^4))`
-/

namespace A399164.P4069160883750986696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -3, 2] [1, -4, -2, 4, -1] n

end

end A399164.P4069160883750986696

noncomputable section

/-- A399164: Number of fixed point free involutions in S_{2n} (or perfect matchings on [2n]) which avoid the patterns {123, 132, 321}.

Offset 0, canonical program `A399164.P4069160883750986696`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399164 (n : ℕ) : ℤ :=
  A399164.P4069160883750986696.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399164.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399172.P1208699379547714089

`2^round(2^n/3)`
-/

namespace A399172.P1208699379547714089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (SequenceMachineLib.roundAway ((2 ^ n : ℚ) / 3) : ℤ)

end

end A399172.P1208699379547714089

noncomputable section

/-- A399172: a(n) = 2^((2^n-(-1)^n)/3).

Offset 0, canonical program `A399172.P1208699379547714089`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399172 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399172.P1208699379547714089.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399172.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399176.P9600605657478409595

`a(n-a(n-2))+a(n-a(n-3))` with `a(0)=4, a(1)=2, a(2)=5, a(3)=3, a(4)=1, a(5)=4, a(6)=7, a(7)=5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399176.P9600605657478409595
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 2, 5, 3, 1, 4, 7, 5] fun n a =>
  a (n - a (n - 2)) + a (n - a (n - 3))

end

end A399176.P9600605657478409595

noncomputable section

/-- A399176: A well-defined quasi-periodic solution to the recurrence (a(n) = a(n-a(n-2)) + a(n-a(n-3))).

Offset 1, canonical program `A399176.P9600605657478409595`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-2))+a(n-a(n-3))` (program `A399176.P9600605657478409595`, by `A399176.P9600605657478409595.correct`). Lean does not check the parsing of the name. -/
def A399176 (n : ℕ) : ℤ :=
  (A399176.P9600605657478409595.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-2))+a(n-a(n-3))` (program `A399176.P9600605657478409595`, by `A399176.P9600605657478409595.correct`). Lean does not check the parsing of the name. -/
def A399176.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399180.P3731468127804606697

`ogf((x+2x^2+x^3+2x^4+x^5)/(1-x^7))`
-/

namespace A399180.P3731468127804606697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 1, 2, 1] [1, 0, 0, 0, 0, 0, 0, -1] n

end

end A399180.P3731468127804606697

noncomputable section

/-- A399180: Period 7: repeat 0,1,2,1,2,1,0.

Offset 0, canonical program `A399180.P3731468127804606697`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399180.anchor (n : ℕ) : A399180 n = [0, 1, 2, 1, 2, 1, 0].getD (n % 7) 0` in `Proof.A399.A399180`. -/
def A399180 (n : ℕ) : ℤ :=
  A399180.P3731468127804606697.a n

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399180.anchor (n : ℕ) : A399180 n = [0, 1, 2, 1, 2, 1, 0].getD (n % 7) 0` in `Proof.A399.A399180`. -/
def A399180.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399185.P9420212230745504611

`a(n-4)+4*a(n-5)+a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=0, a(5)=2, a(6)=0`
-/

namespace A399185.P9420212230745504611
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 0, 0, 2, 0] fun n a =>
  a (n - 4) + 4 * a (n - 5) + a (n - 6)

end

end A399185.P9420212230745504611

noncomputable section

/-- A399185: a(n) is the number of tilings of a 5 X 2n rectangle into Z-tetrominoes and U-pentominoes.

Offset 0, canonical program `A399185.P9420212230745504611`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399185 (n : ℕ) : ℤ :=
  (A399185.P9420212230745504611.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399185.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399228.P7510221602356486404

`∑{#}[n, (-1)^#*(n-#)!*(n+#)!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399228.P7510221602356486404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℤ) * (Nat.factorial (n + k) : ℤ)

end

end A399228.P7510221602356486404

noncomputable section

/-- A399228: a(n) = Sum_{k=0..n} (-1)^k*(n - k)!*(n + k)!.

Offset 0, canonical program `A399228.P7510221602356486404`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*(n-#)!*(n+#)!]` (program `A399228.P7510221602356486404`, by `A399228.P7510221602356486404.correct`). Lean does not check the parsing of the name. -/
def A399228 (n : ℕ) : ℤ :=
  A399228.P7510221602356486404.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*(n-#)!*(n+#)!]` (program `A399228.P7510221602356486404`, by `A399228.P7510221602356486404.correct`). Lean does not check the parsing of the name. -/
def A399228.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399233.P5330481548219971955

`ogf((12-24x+16x^2-4x^3+2x^4)/(1-4x+6x^2-6x^3+5x^4-2x^5+x^6))`
-/

namespace A399233.P5330481548219971955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -24, 16, -4, 2] [1, -4, 6, -6, 5, -2, 1] n

end

end A399233.P5330481548219971955

noncomputable section

/-- A399233: Number of minimal connected dominating sets in the n-antiprism graph.

Offset 3, canonical program `A399233.P5330481548219971955`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399233 (n : ℕ) : ℤ :=
  A399233.P5330481548219971955.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399233.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399258.P9139943054962240312

`floor((row(n)-col(n)+1)*π^(col(n)+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399258.P9139943054962240312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1 : ℝ) * Real.pi ^ (SequenceMachineLib.triCol n + 1)⌋

end

end A399258.P9139943054962240312

noncomputable section

/-- A399258: Rectangular array (r(n, k)), read by descending antidiagonals: r(n, k) = floor(k*Pi^n).

Offset 1, canonical program `A399258.P9139943054962240312`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((row(n)-col(n)+1)*π^(col(n)+1))` (program `A399258.P9139943054962240312`, by `A399258.P9139943054962240312.correct`). Lean does not check the parsing of the name. -/
def A399258 (n : ℕ) : ℤ :=
  A399258.P9139943054962240312.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((row(n)-col(n)+1)*π^(col(n)+1))` (program `A399258.P9139943054962240312`, by `A399258.P9139943054962240312.correct`). Lean does not check the parsing of the name. -/
def A399258.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399324.P15725540353166825345

`1/(n+2)*∑{#}[n, C(2*#, #)*C(n+2, #+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399324.P15725540353166825345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 2 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose (2 * k) k * Nat.choose (n + 2) (k + 1) : ℕ) : ℚ)

end

end A399324.P15725540353166825345

noncomputable section

/-- A399324: a(n) = (1/(n + 2)) * Sum_{k=0..n} binomial(2*k, k) * binomial(n+2, k+1). Row sums of A106534.

Offset 0, canonical program `A399324.P15725540353166825345`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399324 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399324.P15725540353166825345.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399324.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399341.P5948604663381644649

`(n^6+9*n^5+30*n^4+45*n^3+29*n²+6*n)/8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399341.P5948604663381644649
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 6 + 9 * n ^ 5 + 30 * n ^ 4 + 45 * n ^ 3 + 29 * n ^ 2 + 6 * n : ℚ) / 8

end

end A399341.P5948604663381644649

noncomputable section

/-- A399341: a(n) = (n^6 + 9*n^5 + 30*n^4 + 45*n^3 + 29*n^2 + 6*n) / 8. (Row 3 of array A399342.)

Offset 0, canonical program `A399341.P5948604663381644649`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399341.anchor (n : ℕ) : (A399341 n : ℚ) = (n ^ 6 + 9 * n ^ 5 + 30 * n ^ 4 + 45 * n ^ 3 + 29 * n ^ 2 + 6 * n : ℚ) / 8` in `Proof.A399.A399341`. -/
def A399341 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399341.P5948604663381644649.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399341.anchor (n : ℕ) : (A399341 n : ℚ) = (n ^ 6 + 9 * n ^ 5 + 30 * n ^ 4 + 45 * n ^ 3 + 29 * n ^ 2 + 6 * n : ℚ) / 8` in `Proof.A399.A399341`. -/
def A399341.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399352.P14429200933316941259

`ogf((1+3x+x^4-x^5)/(1-5x^2-x^4+x^6))`
-/

namespace A399352.P14429200933316941259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 0, 0, 1, -1] [1, 0, -5, 0, -1, 0, 1] n

end

end A399352.P14429200933316941259

noncomputable section

/-- A399352: Number of independent vertex sets in the n X 2 projective plane graph.

Offset 0, canonical program `A399352.P14429200933316941259`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399352 (n : ℕ) : ℤ :=
  A399352.P14429200933316941259.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399352.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399353.P8469045247543343980

`ogf((2+3x-9x^2+6x^3-9x^4+2x^5+9x^6-4x^7+3x^8-x^9)/(1-12x^2+3x^4+25x^6+2x^8-x^10))`
-/

namespace A399353.P8469045247543343980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, -9, 6, -9, 2, 9, -4, 3, -1] [1, 0, -12, 0, 3, 0, 25, 0, 2, 0, -1] n

end

end A399353.P8469045247543343980

noncomputable section

/-- A399353: Number of independent vertex sets in the n X 3 projective plane graph.

Offset 0, canonical program `A399353.P8469045247543343980`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399353 (n : ℕ) : ℤ :=
  A399353.P8469045247543343980.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399353.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399354.P5833896430700675044

`ogf((3-12x^2-12x^3-x^4)/(1-x-8x^2-6x^3+x^4+x^5))`
-/

namespace A399354.P5833896430700675044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, -12, -12, -1] [1, -1, -8, -6, 1, 1] n

end

end A399354.P5833896430700675044

noncomputable section

/-- A399354: Number of independent vertex sets in the 3 X n Moebius strip graph.

Offset 0, canonical program `A399354.P5833896430700675044`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399354 (n : ℕ) : ℤ :=
  A399354.P5833896430700675044.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399354.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399355.P8661528366666240690

`ogf((2+5x-20x^2-49x^3-10x^4+23x^5-4x^6-3x^7)/(1-x-20x^2-27x^3+14x^4+25x^5-4x^6-5x^7+x^8))`
-/

namespace A399355.P8661528366666240690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 5, -20, -49, -10, 23, -4, -3] [1, -1, -20, -27, 14, 25, -4, -5, 1] n

end

end A399355.P8661528366666240690

noncomputable section

/-- A399355: Number of independent vertex sets in the 4 X n Moebius strip graph.

Offset 0, canonical program `A399355.P8661528366666240690`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399355 (n : ℕ) : ℤ :=
  A399355.P8661528366666240690.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399355.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399357.P4855077862202174180

`ogf((1+4x-12x^2+8x^3-x^4)/(1-3x-12x^2+4x^3+3x^4-x^5))`
-/

namespace A399357.P4855077862202174180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -12, 8, -1] [1, -3, -12, 4, 3, -1] n

end

end A399357.P4855077862202174180

noncomputable section

/-- A399357: Number of independent vertex sets in the 4 X n Klein bottle grid graph.

Offset 0, canonical program `A399357.P4855077862202174180`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399357 (n : ℕ) : ℤ :=
  A399357.P4855077862202174180.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399357.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399384.P7302958641022206687

`(2*n+1)*n!²`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399384.P7302958641022206687
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * Nat.factorial n ^ 2

end

end A399384.P7302958641022206687

noncomputable section

/-- A399384: a(n) = (2*n + 1)*(n!)^2.

Offset 0, canonical program `A399384.P7302958641022206687`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*n!²` (program `A399384.P7302958641022206687`, by `A399384.P7302958641022206687.correct`). Lean does not check the parsing of the name. -/
def A399384 (n : ℕ) : ℤ :=
  (A399384.P7302958641022206687.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n+1)*n!²` (program `A399384.P7302958641022206687`, by `A399384.P7302958641022206687.correct`). Lean does not check the parsing of the name. -/
def A399384.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399405.P16569053505981937419

`6*a(n-1)+10*a(n-2)` with `a(0)=1, a(1)=3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399405.P16569053505981937419
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  6 * a (n - 1) + 10 * a (n - 2)

end

end A399405.P16569053505981937419

noncomputable section

/-- A399405: a(n) = 6*a(n-1) + 10*a(n-2), with a(0)=1 and a(1)=3.

Offset 0, canonical program `A399405.P16569053505981937419`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)+10*a(n-2)` (program `A399405.P16569053505981937419`, by `A399405.P16569053505981937419.correct`). Lean does not check the parsing of the name. -/
def A399405 (n : ℕ) : ℤ :=
  (A399405.P16569053505981937419.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*a(n-1)+10*a(n-2)` (program `A399405.P16569053505981937419`, by `A399405.P16569053505981937419.correct`). Lean does not check the parsing of the name. -/
def A399405.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399443.P12779427697152541881

`n*(n²+3*n+1)*(n+3)!/8`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399443.P12779427697152541881
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n ^ 2 + 3 * n + 1) * Nat.factorial (n + 3) : ℚ) / 8

end

end A399443.P12779427697152541881

noncomputable section

/-- A399443: a(n) = n * (n^2 + 3*n + 1) * (n + 3)! / 8. (Row 3 of array A399444.)

Offset 0, canonical program `A399443.P12779427697152541881`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399443.anchor (n : ℕ) : (A399443 n : ℚ) = (n * (n ^ 2 + 3 * n + 1) * Nat.factorial (n + 3) : ℚ) / 8` in `Proof.A399.A399443`. -/
def A399443 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399443.P12779427697152541881.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399443.anchor (n : ℕ) : (A399443 n : ℚ) = (n * (n ^ 2 + 3 * n + 1) * Nat.factorial (n + 3) : ℚ) / 8` in `Proof.A399.A399443`. -/
def A399443.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399477.P4764234066345403469

`9*C(n+4, 8)+49*C(n+4, 7)+75*C(n+4, 6)+35*C(n+4, 5)+3*C(n+4, 4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399477.P4764234066345403469
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * Nat.choose (n + 4) 8 + 49 * Nat.choose (n + 4) 7 + 75 * Nat.choose (n + 4) 6 + 35 * Nat.choose (n + 4) 5 + 3 * Nat.choose (n + 4) 4

end

end A399477.P4764234066345403469

noncomputable section

/-- A399477: a(n) = 9*binomial(n,8) + 49*binomial(n,7) + 75*binomial(n,6) + 35*binomial(n,5) + 3*binomial(n,4).

Offset 4, canonical program `A399477.P4764234066345403469`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*C(n+4, 8)+49*C(n+4, 7)+75*C(n+4, 6)+35*C(n+4, 5)+3*C(n+4, 4)` (program `A399477.P4764234066345403469`, by `A399477.P4764234066345403469.correct`). Lean does not check the parsing of the name. -/
def A399477 (n : ℕ) : ℤ :=
  (A399477.P4764234066345403469.a (n - 4) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9*C(n+4, 8)+49*C(n+4, 7)+75*C(n+4, 6)+35*C(n+4, 5)+3*C(n+4, 4)` (program `A399477.P4764234066345403469`, by `A399477.P4764234066345403469.correct`). Lean does not check the parsing of the name. -/
def A399477.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399478.P10424283525659201034

`(n+1)*a(n-1)+(n+2)*(n-1)!` with `a(0)=-1`
-/

namespace A399478.P10424283525659201034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n a =>
  (n + 1 : ℤ) * a (n - 1) + ((n + 2) * Nat.factorial ((n : ℤ) - 1).toNat : ℤ)

end

end A399478.P10424283525659201034

noncomputable section

/-- A399478: a(n) = n! * (H_{n-1} - 1/n), where H_n is the n-th harmonic number.

Offset 1, canonical program `A399478.P10424283525659201034`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399478 (n : ℕ) : ℤ :=
  A399478.P10424283525659201034.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399478.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399493.P1639601546475209573

`gcd(n*(n-1), a(n-1)+a(n-2))` with `a(0)=1, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399493.P1639601546475209573
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Int.gcd ((n : ℤ) * ((n : ℤ) - 1)) (a (n - 1) + a (n - 2) : ℤ)

end

end A399493.P1639601546475209573

noncomputable section

/-- A399493: a(1) = a(2) = 1, a(n) = gcd((n-1)*(n-2), a(n-1)+a(n-2)) for n > 2.

Offset 1, canonical program `A399493.P1639601546475209573`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n*(n-1), a(n-1)+a(n-2))` (program `A399493.P1639601546475209573`, by `A399493.P1639601546475209573.correct`). Lean does not check the parsing of the name. -/
def A399493 (n : ℕ) : ℤ :=
  (A399493.P1639601546475209573.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n*(n-1), a(n-1)+a(n-2))` (program `A399493.P1639601546475209573`, by `A399493.P1639601546475209573.correct`). Lean does not check the parsing of the name. -/
def A399493.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399519.P15133205204752964634

`n+1-round(exp(round(log(n+1))))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399519.P15133205204752964634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - SequenceMachineLib.roundAway (Real.exp (SequenceMachineLib.roundAway (Real.log (n + 1 : ℝ)) : ℝ))

end

end A399519.P15133205204752964634

noncomputable section

/-- A399519: a(n) = n - round(exp(round(log(n)))), where round(x) is the nearest integer to x.

Offset 1, canonical program `A399519.P15133205204752964634`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1-round(exp(round(log(n+1))))` (program `A399519.P15133205204752964634`, by `A399519.P15133205204752964634.correct`). Lean does not check the parsing of the name. -/
def A399519 (n : ℕ) : ℤ :=
  A399519.P15133205204752964634.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n+1-round(exp(round(log(n+1))))` (program `A399519.P15133205204752964634`, by `A399519.P15133205204752964634.correct`). Lean does not check the parsing of the name. -/
def A399519.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399532.P4141707571895212141

`2^(n-1)*a(n-1)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399532.P4141707571895212141
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 1) + a (n - 3)

end

end A399532.P4141707571895212141

noncomputable section

/-- A399532: G.f. A(x) satisfies: A(x) = (1 - x^2 + x * A(2*x)) / (1 - x^3).

Offset 0, canonical program `A399532.P4141707571895212141`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399532 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399532.P4141707571895212141.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399532.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399533.P15495638550834500928

`a(n-1)+2^(n-3)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399533.P15495638550834500928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * a (n - 3)

end

end A399533.P15495638550834500928

noncomputable section

/-- A399533: G.f. A(x) satisfies: A(x) = (1 + x^3 * A(2*x)) / (1 - x).

Offset 0, canonical program `A399533.P15495638550834500928`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399533 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399533.P15495638550834500928.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399533.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399534.P8032153606335244007

`2^(n-2)*a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399534.P8032153606335244007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * a (n - 2) + a (n - 3)

end

end A399534.P8032153606335244007

noncomputable section

/-- A399534: G.f. A(x) satisfies: A(x) = (1 + x + x^2 * A(2*x)) / (1 - x^3).

Offset 0, canonical program `A399534.P8032153606335244007`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399534 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399534.P8032153606335244007.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399534.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399536.P7741014011758907903

`a(n-2)+2^(n-3)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399536.P7741014011758907903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 2) + (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * a (n - 3)

end

end A399536.P7741014011758907903

noncomputable section

/-- A399536: G.f. A(x) satisfies: A(x) = (1 + x + x^3 * A(2*x)) / (1 - x^2).

Offset 0, canonical program `A399536.P7741014011758907903`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399536 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399536.P7741014011758907903.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399536.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399538.P8373243976437889193

`2^(n-1)*a(n-1)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A399538.P8373243976437889193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 1) + a (n - 3)

end

end A399538.P8373243976437889193

noncomputable section

/-- A399538: G.f. A(x) satisfies: A(x) = x * (1 + A(2*x)) / (1 - x^3).

Offset 0, canonical program `A399538.P8373243976437889193`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399538 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399538.P8373243976437889193.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399538.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399542.P9741589405166616267

`(row(n)-col(n))*col(n)*((row(n)-col(n))²-col(n)²)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399542.P9741589405166616267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) * (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 - (SequenceMachineLib.triCol n ^ 2 : ℤ)) : ℚ) / 6

end

end A399542.P9741589405166616267

noncomputable section

/-- A399542: Array read by ascending antidiagonals: A(n,k) = n*k*(n^2 - k^2)/6, with n, k >= 0.

Offset 0, canonical program `A399542.P9741589405166616267`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399542.anchor (n : ℕ) : (A399542 n : ℚ) = (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) * (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 - (SequenceMachineLib.triCol n ^ 2 : ℤ)) : ℚ) / 6` in `Proof.A399.A399542`. -/
def A399542 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399542.P9741589405166616267.a n)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A399542.anchor (n : ℕ) : (A399542 n : ℚ) = (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (SequenceMachineLib.triCol n : ℤ) * (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) ^ 2 - (SequenceMachineLib.triCol n ^ 2 : ℤ)) : ℚ) / 6` in `Proof.A399.A399542`. -/
def A399542.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399560.P3438043881530279004

`2^(n-1)*a(n-1)+a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399560.P3438043881530279004
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * a (n - 1) + a (n - 2) + a (n - 3)

end

end A399560.P3438043881530279004

noncomputable section

/-- A399560: G.f. A(x) satisfies: A(x) = (1 - 2*x^2 + x*A(2*x)) / (1 - x^2 - x^3).

Offset 0, canonical program `A399560.P3438043881530279004`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399560 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399560.P3438043881530279004.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399560.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399561.P13876457118130922269

`a(n-1)+2^(n-2)*a(n-2)+a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399561.P13876457118130922269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) + (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * a (n - 2) + a (n - 3)

end

end A399561.P13876457118130922269

noncomputable section

/-- A399561: G.f. A(x) satisfies: A(x) = (1 - x^2 + x^2 * A(2*x)) / (1 - x - x^3).

Offset 0, canonical program `A399561.P13876457118130922269`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399561 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399561.P13876457118130922269.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399561.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399562.P7116375726050139193

`a(n-1)+a(n-2)+2^(n-3)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A399562.P7116375726050139193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 1) + a (n - 2) + (2 : ℚ) ^ ((n : ℤ) - 3 : ℤ) * a (n - 3)

end

end A399562.P7116375726050139193

noncomputable section

/-- A399562: G.f. A(x) satisfies: A(x) = (1 - x^2 + x^3 * A(2*x)) / (1 - x - x^2).

Offset 0, canonical program `A399562.P7116375726050139193`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399562 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399562.P7116375726050139193.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399562.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399564.P8159499002176019174

`ogf((10-4x)/(1-5x+x^2))`
-/

namespace A399564.P8159499002176019174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [10, -4] [1, -5, 1] n

end

end A399564.P8159499002176019174

noncomputable section

/-- A399564: Number of perfect matchings of the 3 X 2n grid graph embedded on the Klein bottle.

Offset 1, canonical program `A399564.P8159499002176019174`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399564 (n : ℕ) : ℤ :=
  A399564.P8159499002176019174.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399564.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399581.P14488087694834106052

`floor((n+1)/(7*log(2)*(ceil((n+1)*log2(7))-(n+1)*log2(7))))`
-/

namespace A399581.P14488087694834106052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / (7 * Real.log (2 : ℝ) * ((⌈(n + 1 : ℝ) * Real.logb 2 (7 : ℝ)⌉ : ℝ) - (n + 1 : ℝ) * Real.logb 2 (7 : ℝ)))⌋

end

end A399581.P14488087694834106052

noncomputable section

/-- A399581: Upper bound for the smallest term of a cycle of the 7x+1 map with n odd terms: a(n) = floor(n/(7*log(2)*(ceiling(n*log_2(7)) - n*log_2(7)))).

Offset 1, canonical program `A399581.P14488087694834106052`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A399581 (n : ℕ) : ℤ :=
  A399581.P14488087694834106052.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A399581.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A399615.P14147135890609384364

`2^(2^(n+1)-2*(n+1)-1)+2^(2^n-(n+1)-1)`
-/

namespace A399615.P14147135890609384364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((2 ^ (n + 1) : ℤ) - (2 * (n + 1) : ℤ) - 1 : ℤ) + (2 : ℚ) ^ ((2 ^ n : ℤ) - (n + 1 : ℤ) - 1 : ℤ)

end

end A399615.P14147135890609384364

noncomputable section

/-- A399615: Number of non-isomorphic perfect hierarchical matching (PHM) trees on 2^n vertices.

Offset 1, canonical program `A399615.P14147135890609384364`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399615 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A399615.P14147135890609384364.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399615.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399619.P17223841901192138433

`(2^(n+1)-1)^(n+1)-(2^(n+1)-2)^(n+1)`
-/

namespace A399619.P17223841901192138433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ (n + 1) : ℤ) - 1) ^ (n + 1) - ((2 ^ (n + 1) : ℤ) - 2) ^ (n + 1)

end

end A399619.P17223841901192138433

noncomputable section

/-- A399619: Number of ordered n-edge multihypergraphs on n labeled vertices with no isolated vertex and with at least one vertex contained in every edge.

Offset 1, canonical program `A399619.P17223841901192138433`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399619 (n : ℕ) : ℤ :=
  A399619.P17223841901192138433.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399619.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399634.P11146309396191454151

`ogf((x^2+x^3-4x^4-2x^5)/(1-3x-3x^2+15x^3-4x^4-18x^5+12x^6))`
-/

namespace A399634.P11146309396191454151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 1, -4, -2] [1, -3, -3, 15, -4, -18, 12] n

end

end A399634.P11146309396191454151

noncomputable section

/-- A399634: a(n) is the number of ways to partition the first n positive integers into exactly three nonempty lists, each arranged in increasing order, such that no two adjacent integers within a list have the same parity.

Offset 1, canonical program `A399634.P11146309396191454151`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399634 (n : ℕ) : ℤ :=
  A399634.P11146309396191454151.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399634.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399641.P6054218575875225660

`∑{#}[n, 2^#*C(#+2, 2)*C(3*n+4, n-#)]`
-/

namespace A399641.P6054218575875225660
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * Nat.choose (k + 2) 2 * Nat.choose (3 * n + 4) ((n : ℤ) - (k : ℤ)).toNat

end

end A399641.P6054218575875225660

noncomputable section

/-- A399641: Expansion of g^5/(3-2*g)^4, where g = 1+x*g^3 is the g.f. of A001764.

Offset 0, canonical program `A399641.P6054218575875225660`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399641 (n : ℕ) : ℤ :=
  (A399641.P6054218575875225660.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399641.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399642.P1896916165972826017

`∑{#}[n, 3^#*C(#+2, 2)*C(4*n+5, n-#)]`
-/

namespace A399642.P1896916165972826017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * Nat.choose (k + 2) 2 * Nat.choose (4 * n + 5) ((n : ℤ) - (k : ℤ)).toNat

end

end A399642.P1896916165972826017

noncomputable section

/-- A399642: Expansion of g^6/(4-3*g)^4, where g = 1+x*g^4 is the g.f. of A002293.

Offset 0, canonical program `A399642.P1896916165972826017`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399642 (n : ℕ) : ℤ :=
  (A399642.P1896916165972826017.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399642.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399643.P4450374185087043687

`∑{#}[n, 4^#*C(#+2, 2)*C(5*n+6, n-#)]`
-/

namespace A399643.P4450374185087043687
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 4 ^ k * Nat.choose (k + 2) 2 * Nat.choose (5 * n + 6) ((n : ℤ) - (k : ℤ)).toNat

end

end A399643.P4450374185087043687

noncomputable section

/-- A399643: Expansion of g^7/(5-4*g)^4, where g = 1+x*g^5 is the g.f. of A002294.

Offset 0, canonical program `A399643.P4450374185087043687`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399643 (n : ℕ) : ℤ :=
  (A399643.P4450374185087043687.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399643.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399644.P5474004107521447092

`∑{#}[n, 5^#*C(#+2, 2)*C(6*n+7, n-#)]`
-/

namespace A399644.P5474004107521447092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 5 ^ k * Nat.choose (k + 2) 2 * Nat.choose (6 * n + 7) ((n : ℤ) - (k : ℤ)).toNat

end

end A399644.P5474004107521447092

noncomputable section

/-- A399644: Expansion of g^8/(6-5*g)^4, where g = 1+x*g^6 is the g.f. of A002295.

Offset 0, canonical program `A399644.P5474004107521447092`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399644 (n : ℕ) : ℤ :=
  (A399644.P5474004107521447092.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399644.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399645.P10912571114058594174

`∑{#}[n, 6^#*C(#+2, 2)*C(7*n+8, n-#)]`
-/

namespace A399645.P10912571114058594174
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 6 ^ k * Nat.choose (k + 2) 2 * Nat.choose (7 * n + 8) ((n : ℤ) - (k : ℤ)).toNat

end

end A399645.P10912571114058594174

noncomputable section

/-- A399645: Expansion of g^9/(7-6*g)^4, where g = 1+x*g^7 is the g.f. of A002296.

Offset 0, canonical program `A399645.P10912571114058594174`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399645 (n : ℕ) : ℤ :=
  (A399645.P10912571114058594174.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399645.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399773.P204488252996263267

`a(a(n-1)-1)+a(n-a(n-1))+(-1)^(n+1)` with `a(0)=1, a(1)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399773.P204488252996263267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (a (n - 1) - 1).toNat + a ((n : ℤ) - a (n - 1)).toNat + (-1) ^ (n + 1)

end

end A399773.P204488252996263267

noncomputable section

/-- A399773: a(1) = a(2) = 1; for n > 2, a(n) = a(a(n-1)) + a(n-a(n-1)) + (-1)^n.

Offset 1, canonical program `A399773.P204488252996263267`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(n-1)-1)+a(n-a(n-1))+(-1)^(n+1)` (program `A399773.P204488252996263267`, by `A399773.P204488252996263267.correct`). Lean does not check the parsing of the name. -/
def A399773 (n : ℕ) : ℤ :=
  A399773.P204488252996263267.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(a(n-1)-1)+a(n-a(n-1))+(-1)^(n+1)` (program `A399773.P204488252996263267`, by `A399773.P204488252996263267.correct`). Lean does not check the parsing of the name. -/
def A399773.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399776.P13636545612024227465

`8*a(n-1)+10*a(n-2)` with `a(0)=1, a(1)=4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A399776.P13636545612024227465
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4] fun n a =>
  8 * a (n - 1) + 10 * a (n - 2)

end

end A399776.P13636545612024227465

noncomputable section

/-- A399776: a(n) = 8*a(n-1) + 10*a(n-2), with a(0)=1 and a(1)=4.

Offset 0, canonical program `A399776.P13636545612024227465`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)+10*a(n-2)` (program `A399776.P13636545612024227465`, by `A399776.P13636545612024227465.correct`). Lean does not check the parsing of the name. -/
def A399776 (n : ℕ) : ℤ :=
  (A399776.P13636545612024227465.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*a(n-1)+10*a(n-2)` (program `A399776.P13636545612024227465`, by `A399776.P13636545612024227465.correct`). Lean does not check the parsing of the name. -/
def A399776.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A399779.P880496459967477716

`∑[ceil(∏{e}[2*(n+1), -floor(1/#)]/2)]+1`
-/

namespace A399779.P880496459967477716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∏ p ∈ Nat.primeFactors (f2 n), (-⌊1 / (Nat.factorization (f2 n) p : ℚ)⌋) : ℤ) : ℚ) / 2⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A399779.P880496459967477716

noncomputable section

/-- A399779: Maximum size of a subset S of {1,...,n} such that x does not divide y*z for any x,y,z in S with x != y and x != z.

Offset 1, canonical program `A399779.P880496459967477716`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. -/
def A399779 (n : ℕ) : ℤ :=
  A399779.P880496459967477716.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 127 terms. -/
def A399779.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A399787.P17782709472296736247

`(2-∑{p}[n^3, val(#, 11)]^(n/10))²%(∑{digits}[n, 10^#]%9)+1`
-/

namespace A399787.P17782709472296736247
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((2 - ((∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p 11 : ℕ) : ℝ) ^ ((n : ℚ) / 10 : ℝ)) ^ 2)) ((((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => 10 ^ x).sum % 9 : ℕ) : ℤ) + 1

end

end A399787.P17782709472296736247

noncomputable section

/-- A399787: Length of the longest palindromic substring of n written in base 10.

Offset 0, canonical program `A399787.P17782709472296736247`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A399787 (n : ℕ) : ℤ :=
  A399787.P17782709472296736247.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. -/
def A399787.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A399862.P15886220389689248667

`row(n)-col(n)+T(n-2,k-1)` with `a(0)=0`
-/

namespace A399862.P15886220389689248667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUp2Left a n

end

end A399862.P15886220389689248667

noncomputable section

/-- A399862: Triangle read by rows: T(n,k) = binomial(n-k+1, 2) - [n-k+1 > k] * binomial(n-2*k+1, 2), k = 1..n, where brackets are Iverson.

Offset 1, canonical program `A399862.P15886220389689248667`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A399862 (n : ℕ) : ℤ :=
  A399862.P15886220389689248667.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A399862.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A399895.P11467219755292368331

`a(n-a(n-3))+a(n-a(n-6))-(-1)^(n+1)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3, a(4)=5, a(5)=1, a(6)=5, a(7)=7`
-/

namespace A399895.P11467219755292368331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 3, 5, 1, 5, 7] fun n a =>
  a ((n : ℤ) - a (n - 3)).toNat + a ((n : ℤ) - a (n - 6)).toNat - (-1) ^ (n + 1)

end

end A399895.P11467219755292368331

noncomputable section

/-- A399895: Parity-perturbed Hofstadter-type sequence with delays 3 and 6 and initial values (1,1,3,3,5,1).

Offset 1, canonical program `A399895.P11467219755292368331`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399895 (n : ℕ) : ℤ :=
  A399895.P11467219755292368331.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399895.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399934.P14325894849498318737

`ogf((6+2x+x^2-3x^3)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A399934.P14325894849498318737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 2, 1, -3] [1, -2, 1, -1, 2, -1] n

end

end A399934.P14325894849498318737

noncomputable section

/-- A399934: Six times the maximum area of the convex hull of a polyhex with n cells, where each hexagonal cell has area 1.

Offset 1, canonical program `A399934.P14325894849498318737`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399934 (n : ℕ) : ℤ :=
  A399934.P14325894849498318737.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399934.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A399998.P756939935722183912

`a(n-1-a(a(n-1))²)+1` with `a(0)=0`
-/

namespace A399998.P756939935722183912
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a ((n : ℤ) - 1 - (a (a (n - 1)) ^ 2 : ℤ)).toNat + 1

end

end A399998.P756939935722183912

noncomputable section

/-- A399998: a(n+1) = a(n-a(a(n))^2) + 1, a(0) = 0.

Offset 0, canonical program `A399998.P756939935722183912`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399998 (n : ℕ) : ℤ :=
  (A399998.P756939935722183912.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A399998.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400043.P585359248345907106

`ogf((1+5x+5x^2-x^3-x^5)/(1-2x+2x^3-x^4))`
-/

namespace A400043.P585359248345907106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 5, -1, 0, -1] [1, -2, 0, 2, -1] n

end

end A400043.P585359248345907106

noncomputable section

/-- A400043: Maximum number of unit-cube interiors intersected by a plane in an n X n X n subdivision of a cube.

Offset 1, canonical program `A400043.P585359248345907106`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400043 (n : ℕ) : ℤ :=
  A400043.P585359248345907106.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400043.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400050.P11117413035217183863

`ogf((1+x+2x^2+3x^3+x^4+2x^5-2x^6)/(1-x-x^3-x^4+2x^6))`
-/

namespace A400050.P11117413035217183863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 3, 1, 2, -2] [1, -1, 0, -1, -1, 0, 2] n

end

end A400050.P11117413035217183863

noncomputable section

/-- A400050: Number of steps remaining when a strip of paper folded in half n times the same way is opened so that every fold is a right angle and walked in 2^n unit steps from the tip held still during the first fold, erasing each loop as soon as the walk closes it.

Offset 0, canonical program `A400050.P11117413035217183863`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400050 (n : ℕ) : ℤ :=
  A400050.P11117413035217183863.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400050.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400076.P11046210788107064811

`ogf((4+5x+2x^2-x^3-2x^4-2x^5)/(1-x-3x^3+x^4+2x^6))`
-/

namespace A400076.P11046210788107064811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 5, 2, -1, -2, -2] [1, -1, 0, -3, 1, 0, 2] n

end

end A400076.P11046210788107064811

noncomputable section

/-- A400076: Number of nonzero terms in 1 - Product_{uv} (1 - x_u*x_v) reduced modulo x_i^2 = x_i, where the product is over the edges uv of the cycle graph C_n.

Offset 3, canonical program `A400076.P11046210788107064811`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400076 (n : ℕ) : ℤ :=
  A400076.P11046210788107064811.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400076.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400077.P13739268436135622990

`ogf((1+7x-12x^3)/(1-2x-7x^2+4x^3+20x^4-16x^5))`
-/

namespace A400077.P13739268436135622990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 0, -12] [1, -2, -7, 4, 20, -16] n

end

end A400077.P13739268436135622990

noncomputable section

/-- A400077: Number of nonzero terms in 1 - Product_{uv} (1 - x_u*x_v) reduced modulo x_i^2 = x_i, where the product is over the edges uv of the ladder graph P_2 X P_n.

Offset 1, canonical program `A400077.P13739268436135622990`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400077 (n : ℕ) : ℤ :=
  A400077.P13739268436135622990.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400077.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400084.P2830063592732894171

`a(n-1)+(n-1)*a(n-2)+3/2*(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A400084.P2830063592732894171
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 1) + ((n : ℤ) - 1 : ℚ) * a (n - 2) + (3 : ℚ) / 2 * ((n : ℤ) - 1 : ℚ) * ((n : ℤ) - 2 : ℚ) * a (n - 3)

end

end A400084.P2830063592732894171

noncomputable section

/-- A400084: Number of sets of vertex-disjoint subgraphs of K_n, where each subgraph is connected and has one or two edges.

Offset 0, canonical program `A400084.P2830063592732894171`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400084 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A400084.P2830063592732894171.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400084.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400126.P6385519365283133117

`ogf((x+x^2+x^3+x^4+x^5+x^6+x^7+x^8+x^9)/(1-x-9x^9+9x^10-10x^18+10x^19))`
-/

namespace A400126.P6385519365283133117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1, 1, 1, 1, 1, 1, 1] [1, -1, 0, 0, 0, 0, 0, 0, 0, -9, 9, 0, 0, 0, 0, 0, 0, 0, -10, 10] n

end

end A400126.P6385519365283133117

noncomputable section

/-- A400126: Nonnegative integers such that every adjacent pair of digits sums to exactly 9.

Offset 1, canonical program `A400126.P6385519365283133117`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400126 (n : ℕ) : ℤ :=
  A400126.P6385519365283133117.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400126.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400147.P9711601346480659351

`ogf((1+x+x^2+6x^3-x^4+6x^5)/(1-x+x^2-9x^3+9x^4-9x^5+8x^6-8x^7+8x^8))`
-/

namespace A400147.P9711601346480659351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 6, -1, 6] [1, -1, 1, -9, 9, -9, 8, -8, 8] n

end

end A400147.P9711601346480659351

noncomputable section

/-- A400147: a(n) is the number of moves required in the Tower of Hanoi puzzle with 3 pegs labeled 0..2 to transfer n disks labeled 1..n with disk k initially placed on peg (k mod 3) and finishing with all disks on peg 0.

Offset 1, canonical program `A400147.P9711601346480659351`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400147 (n : ℕ) : ℤ :=
  A400147.P9711601346480659351.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400147.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400150.P11417170207411611835

`abs(2*a(n-1)-a(n-2)-2)` with `a(0)=0, a(1)=1`
-/

namespace A400150.P11417170207411611835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  |2 * a (n - 1) - a (n - 2) - 2|

end

end A400150.P11417170207411611835

noncomputable section

/-- A400150: a(n) = |2*a(n-1) - a(n-2) - 2|, with a(0) = 0 and a(1) = 1.

Offset 0, canonical program `A400150.P11417170207411611835`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400150 (n : ℕ) : ℤ :=
  A400150.P11417170207411611835.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400150.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400197.P16747218055785228810

`ogf((x-x^2+x^3+2x^4-x^5)/(1-3x+3x^2-x^3))`
-/

namespace A400197.P16747218055785228810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 1, 2, -1] [1, -3, 3, -1] n

end

end A400197.P16747218055785228810

noncomputable section

/-- A400197: The union of the squares (A000290) and the integer 2.

Offset 0, canonical program `A400197.P16747218055785228810`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400197 (n : ℕ) : ℤ :=
  A400197.P16747218055785228810.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400197.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400221.P8547259443277624216

`(n+1)^3*(5*n+1)`
-/

namespace A400221.P8547259443277624216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3 * (5 * n + 1)

end

end A400221.P8547259443277624216

noncomputable section

/-- A400221: Number of divisors of 3360^n.

Offset 0, canonical program `A400221.P8547259443277624216`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400221 (n : ℕ) : ℤ :=
  (A400221.P8547259443277624216.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400221.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400232.P17183186116095233365

`6*(n+1)²+2-n^3`
-/

namespace A400232.P17183186116095233365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * (n + 1) ^ 2 + 2 : ℤ) - (n ^ 3 : ℤ)

end

end A400232.P17183186116095233365

noncomputable section

/-- A400232: a(n) is the number of boundary lattice points minus the number of interior lattice points of the cube [0,n] X [0,n] X [0,n].

Offset 1, canonical program `A400232.P17183186116095233365`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400232 (n : ℕ) : ℤ :=
  A400232.P17183186116095233365.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400232.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400233.P10225734584980570909

`(n+2)^4-2*n^4`
-/

namespace A400233.P10225734584980570909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 4 : ℤ) - (2 * n ^ 4 : ℤ)

end

end A400233.P10225734584980570909

noncomputable section

/-- A400233: a(n) is the number of boundary lattice points minus the number of interior lattice points of the 4-dimensional cube [0,n]^4.

Offset 1, canonical program `A400233.P10225734584980570909`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400233 (n : ℕ) : ℤ :=
  A400233.P10225734584980570909.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400233.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400235.P10748469401122614443

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=6, a(1)=18, a(2)=36, a(3)=57`
-/

namespace A400235.P10748469401122614443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 18, 36, 57] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A400235.P10748469401122614443

noncomputable section

/-- A400235: a(n) is the number of boundary lattice points minus the number of interior lattice points of the prism with vertices (0,0,0), (n,0,0), (0,n,0), (0,0,n), (n,0,n) and (0,n,n).

Offset 1, canonical program `A400235.P10748469401122614443`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400235 (n : ℕ) : ℤ :=
  A400235.P10748469401122614443.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400235.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400445.P7356954288380415145

`(n-1)/(n+1)*(2*a(n-1)+15*a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A400445.P7356954288380415145
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  ((n : ℤ) - 1 : ℚ) / (n + 1 : ℚ) * (2 * a (n - 1) + 15 * a (n - 2))

end

end A400445.P7356954288380415145

noncomputable section

/-- A400445: a(n) = (n-1)*(2*a(n-1) + 15*a(n-2))/(n+1) with a(0)=1, a(1)=0.

Offset 0, canonical program `A400445.P7356954288380415145`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400445 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A400445.P7356954288380415145.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400445.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400481.P10761418245943351588

`ogf((x+106x^2+9x^3+348x^4+9x^5+106x^6+x^7)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`
-/

namespace A400481.P10761418245943351588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 106, 9, 348, 9, 106, 1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] n

end

end A400481.P10761418245943351588

noncomputable section

/-- A400481: Generalized hypericosahedral numbers: k*(145*k^3 - 280*k^2 + 179*k - 38)/6, k = 0, +-1, +-2, +-3, ...

Offset 0, canonical program `A400481.P10761418245943351588`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400481 (n : ℕ) : ℤ :=
  A400481.P10761418245943351588.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400481.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400507.P8321498115917005294

`(row(n)-col(n)+1)*(row(n)-col(n)+3)^col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400507.P8321498115917005294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1) * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 3) ^ SequenceMachineLib.triCol n

end

end A400507.P8321498115917005294

noncomputable section

/-- A400507: Square array A(n,k) = k*(k+2)^(n-1), n >= 1, k >= 1, read by antidiagonals.

Offset 1, canonical program `A400507.P8321498115917005294`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-col(n)+1)*(row(n)-col(n)+3)^col(n)` (program `A400507.P8321498115917005294`, by `A400507.P8321498115917005294.correct`). Lean does not check the parsing of the name. -/
def A400507 (n : ℕ) : ℤ :=
  A400507.P8321498115917005294.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)-col(n)+1)*(row(n)-col(n)+3)^col(n)` (program `A400507.P8321498115917005294`, by `A400507.P8321498115917005294.correct`). Lean does not check the parsing of the name. -/
def A400507.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400512.P8796722601478653191

`ogf((x-x^2)/(1-9x+15x^2+20x^3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400512.P8796722601478653191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -9, 15, 20] n

end

end A400512.P8796722601478653191

noncomputable section

/-- A400512: Expansion of g.f. x*(1-x)/((1-4*x)*(1-5*x-5*x^2)).

Offset 0, canonical program `A400512.P8796722601478653191`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-x^2)/(1-9x+15x^2+20x^3))` (program `A400512.P8796722601478653191`, by `A400512.P8796722601478653191.correct`). Lean does not check the parsing of the name. -/
def A400512 (n : ℕ) : ℤ :=
  A400512.P8796722601478653191.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-x^2)/(1-9x+15x^2+20x^3))` (program `A400512.P8796722601478653191`, by `A400512.P8796722601478653191.correct`). Lean does not check the parsing of the name. -/
def A400512.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400515.P13484862725235951499

`27*a(n-1)-204*a(n-2)+448*a(n-3)` with `a(0)=0, a(1)=0, a(2)=9`
-/

namespace A400515.P13484862725235951499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 9] fun n a =>
  27 * a (n - 1) - 204 * a (n - 2) + 448 * a (n - 3)

end

end A400515.P13484862725235951499

noncomputable section

/-- A400515: a(n) = (16^n + 3*4^n - 4*7^n)/12.

Offset 0, canonical program `A400515.P13484862725235951499`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(16^n+3*4^n-4*7^n)/12` (program `A400515.P7561032127694278361`, by `A400515.P7561032127694278361.correct`). Lean does not check the parsing of the name. -/
def A400515 (n : ℕ) : ℤ :=
  A400515.P13484862725235951499.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(16^n+3*4^n-4*7^n)/12` (program `A400515.P7561032127694278361`, by `A400515.P7561032127694278361.correct`). Lean does not check the parsing of the name. -/
def A400515.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400537.P12261565336202433379

`ogf((1+28x+102x^2+60x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A400537.P12261565336202433379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 28, 102, 60, 1] [1, -5, 10, -10, 5, -1] n

end

end A400537.P12261565336202433379

noncomputable section

/-- A400537: Number of lattice points of the 24-cell whose vertices are the permutations of (+-n, +-n, 0, 0).

Offset 0, canonical program `A400537.P12261565336202433379`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400537 (n : ℕ) : ℤ :=
  A400537.P12261565336202433379.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400537.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400538.P9723494666094230779

`ogf((1+95x+231x^2+41x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A400538.P9723494666094230779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 95, 231, 41] [1, -4, 6, -4, 1] n

end

end A400538.P9723494666094230779

noncomputable section

/-- A400538: Number of lattice points of the truncated tetrahedron whose vertices are the permutations of (+-n, +-n, +-3n) with an even number of minus signs.

Offset 0, canonical program `A400538.P9723494666094230779`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400538 (n : ℕ) : ℤ :=
  A400538.P9723494666094230779.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400538.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400539.P8976220556064503326

`ogf((1+127x+367x^2+81x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A400539.P8976220556064503326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 127, 367, 81] [1, -4, 6, -4, 1] n

end

end A400539.P8976220556064503326

noncomputable section

/-- A400539: Number of lattice points of the tetrakis hexahedron whose vertices are (+-3n,0,0), (0,+-3n,0), (0,0,+-3n) and (+-2n,+-2n,+-2n).

Offset 0, canonical program `A400539.P8976220556064503326`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400539 (n : ℕ) : ℤ :=
  A400539.P8976220556064503326.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400539.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400561.P7401441228568277259

`2*(C(n+2, 2)+C(n+2, 4))`
-/

namespace A400561.P7401441228568277259
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (Nat.choose (n + 2) 2 + Nat.choose (n + 2) 4)

end

end A400561.P7401441228568277259

noncomputable section

/-- A400561: a(n) is the maximum numbers of regions (both closed or open) outside a strictly convex n-polygon, delimited by the n edges and the n*(n-3)/2 diagonals of the polygon itself, where all these elements (edges and diagonals) are extended to infinity as straight lines.

Offset 2, canonical program `A400561.P7401441228568277259`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400561 (n : ℕ) : ℤ :=
  (A400561.P7401441228568277259.a (n - 2) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400561.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400576.P7057297574492566454

`1/(n+1)*∑{#}[n, C(n+1+#-1, #)*C((n+1)², n+1-#-1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400576.P7057297574492566454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (n + 1 : ℚ) * ((∑ k ∈ Finset.range (f1 n + 1), Nat.choose ((n + 1 + k : ℤ) - 1).toNat k * Nat.choose ((n + 1) ^ 2) ((n + 1 : ℤ) - (k : ℤ) - 1).toNat : ℕ) : ℚ)

end

end A400576.P7057297574492566454

noncomputable section

/-- A400576: a(n) = (1/n) * Sum_{k=0..n-1} binomial(n+k-1,k) * binomial(n^2,n-k-1).

Offset 1, canonical program `A400576.P7057297574492566454`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400576 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A400576.P7057297574492566454.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400576.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400600.P17660083374031253727

`ogf((3x-9x^2+10x^3-4x^4+x^7-5x^8+10x^9-12x^10+11x^11-7x^12+2x^13)/(1-6x+14x^2-16x^3+9x^4-2x^5))`
-/

namespace A400600.P17660083374031253727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, -9, 10, -4, 0, 0, 1, -5, 10, -12, 11, -7, 2] [1, -6, 14, -16, 9, -2] n

end

end A400600.P17660083374031253727

noncomputable section

/-- A400600: Largest m such that one defective in an m-item set and one in a disjoint 5-item set can always be identified in at most n adaptive tests, each returning the number of defectives in a selected subset (0 if no positive m is feasible).

Offset 2, canonical program `A400600.P17660083374031253727`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400600 (n : ℕ) : ℤ :=
  A400600.P17660083374031253727.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400600.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400618.P17226277710200307283

`ogf((1+17x+11x^2+3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A400618.P17226277710200307283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 17, 11, 3] [1, -4, 6, -4, 1] n

end

end A400618.P17226277710200307283

noncomputable section

/-- A400618: Sum of the distinct entries in the central row and central column of the (2*n + 1) X (2*n + 1) square spiral.

Offset 0, canonical program `A400618.P17226277710200307283`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400618 (n : ℕ) : ℤ :=
  A400618.P17226277710200307283.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400618.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400621.P11874990602779877689

`(n+1)*ceil((n+1)/ϕ)+(n+1)*n/2`
-/

namespace A400621.P11874990602779877689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ⌈(n + 1 : ℝ) / Real.goldenRatio⌉ : ℚ) + ((n + 1) * n : ℚ) / 2

end

end A400621.P11874990602779877689

noncomputable section

/-- A400621: Row sums of a triangle where row n consists of the smallest n available positive integers, and each integer k is removed from the pool of available integers after appearing in k rows.

Offset 1, canonical program `A400621.P11874990602779877689`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400621 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A400621.P11874990602779877689.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400621.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400624.P5023237204715447557

`3*a(n-3)+3*a(n-4)+4*a(n-5)+2*a(n-6)+a(n-7)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=3, a(4)=3, a(5)=4, a(6)=11`
-/

namespace A400624.P5023237204715447557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 3, 3, 4, 11] fun n a =>
  3 * a (n - 3) + 3 * a (n - 4) + 4 * a (n - 5) + 2 * a (n - 6) + a (n - 7)

end

end A400624.P5023237204715447557

noncomputable section

/-- A400624: Number of dense tilings of a 5 X n rectangle by unit squares and the Ferrers tile (3,1,1).

Offset 0, canonical program `A400624.P5023237204715447557`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400624 (n : ℕ) : ℤ :=
  (A400624.P5023237204715447557.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400624.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400630.P15238254531042592611

`floor((n+5)²/2)-10`
-/

namespace A400630.P15238254531042592611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 5) ^ 2 : ℚ) / 2⌋ - 10

end

end A400630.P15238254531042592611

noncomputable section

/-- A400630: Number of semi-meanders with n crossings and winding number n-4, for n >= 4.

Offset 4, canonical program `A400630.P15238254531042592611`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400630 (n : ℕ) : ℤ :=
  A400630.P15238254531042592611.a (n - 4)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400630.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400652.P6583452065758256833

`a(n-1)*a(floor(n/2))+n` with `a(0)=1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400652.P6583452065758256833
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * a ⌊(n : ℚ) / 2⌋.toNat + n

end

end A400652.P6583452065758256833

noncomputable section

/-- A400652: a(0) = 1; a(n) = a(n-1)*a(floor(n/2)) + n for n >= 1.

Offset 0, canonical program `A400652.P6583452065758256833`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(floor(n/2))+n` (program `A400652.P6583452065758256833`, by `A400652.P6583452065758256833.correct`). Lean does not check the parsing of the name. -/
def A400652 (n : ℕ) : ℤ :=
  (A400652.P6583452065758256833.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(floor(n/2))+n` (program `A400652.P6583452065758256833`, by `A400652.P6583452065758256833.correct`). Lean does not check the parsing of the name. -/
def A400652.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400664.P17659407087172067860

`(n+1)*(∑{#}[n+1, C(n+1, #)²*2^#]-1)/2`
-/

namespace A400664.P17659407087172067860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((∑ k ∈ Finset.range (f1 n + 1), Nat.choose (n + 1) k ^ 2 * 2 ^ k : ℕ) : ℤ) - 1) : ℚ) / 2

end

end A400664.P17659407087172067860

noncomputable section

/-- A400664: Expansion of g.f. ((3 - z)/(z^2 - 6*z + 1)^(3/2) - 1/(z - 1)^2) / 2.

Offset 0, canonical program `A400664.P17659407087172067860`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400664 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A400664.P17659407087172067860.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400664.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400671.P12732179933824227219

`row(n)+C(col(n), 2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400671.P12732179933824227219
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + Nat.choose (SequenceMachineLib.triCol n) 2

end

end A400671.P12732179933824227219

noncomputable section

/-- A400671: Triangle read by rows: T(n, k) = n + binomial(k, 2).

Offset 0, canonical program `A400671.P12732179933824227219`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `row(n)+C(col(n), 2)` (program `A400671.P12732179933824227219`, by `A400671.P12732179933824227219.correct`). Lean does not check the parsing of the name. -/
def A400671 (n : ℕ) : ℤ :=
  (A400671.P12732179933824227219.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `row(n)+C(col(n), 2)` (program `A400671.P12732179933824227219`, by `A400671.P12732179933824227219.correct`). Lean does not check the parsing of the name. -/
def A400671.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400699.P5324175900768312914

`ogf((3+x+2x^2-3x^3+5x^4-2x^5)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A400699.P5324175900768312914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, 2, -3, 5, -2] [1, -2, 1, -1, 2, -1] n

end

end A400699.P5324175900768312914

noncomputable section

/-- A400699: Start with a set of three adjacent collinear points in a hexagonal lattice. Every iteration, add to the set the points in the lattice which are adjacent to at least two points already in the set. This sequence gives the number of points in the set after n iterations.

Offset 0, canonical program `A400699.P5324175900768312914`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400699 (n : ℕ) : ℤ :=
  A400699.P5324175900768312914.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400699.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400700.P1160826016266712974

`ogf((4+2x+2x^2-4x^3+2x^4)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A400700.P1160826016266712974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, 2, -4, 2] [1, -2, 1, -1, 2, -1] n

end

end A400700.P1160826016266712974

noncomputable section

/-- A400700: Start with a set of four adjacent collinear points in a hexagonal lattice. Every iteration, add to the set the points in the lattice which are adjacent to at least two points already in the set. This sequence gives the number of points in the set after n iterations.

Offset 0, canonical program `A400700.P1160826016266712974`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400700 (n : ℕ) : ℤ :=
  A400700.P1160826016266712974.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400700.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400701.P3330372214790239244

`ogf((5+3x+2x^2-5x^3+x^4-2x^5+2x^6)/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A400701.P3330372214790239244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 3, 2, -5, 1, -2, 2] [1, -2, 1, -1, 2, -1] n

end

end A400701.P3330372214790239244

noncomputable section

/-- A400701: Start with a set of five adjacent collinear points in a hexagonal lattice. Every iteration, add to the set the points in the lattice which are adjacent to at least two points already in the set. This sequence gives the number of points in the set after n iterations.

Offset 0, canonical program `A400701.P3330372214790239244`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400701 (n : ℕ) : ℤ :=
  A400701.P3330372214790239244.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400701.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400753.P10274350832908785409

`ogf((1-6x+9x^2)/(1-10x+27x^2-27x^3))`
-/

namespace A400753.P10274350832908785409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 9] [1, -10, 27, -27] n

end

end A400753.P10274350832908785409

noncomputable section

/-- A400753: Row sums of the Riordan array (1/(1-3*x), x/(1-3*x)^3).

Offset 0, canonical program `A400753.P10274350832908785409`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400753 (n : ℕ) : ℤ :=
  A400753.P10274350832908785409.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400753.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400754.P4279432807320805709

`ogf((1-3x)/(1-10x+27x^2-27x^3))`
-/

namespace A400754.P4279432807320805709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -10, 27, -27] n

end

end A400754.P4279432807320805709

noncomputable section

/-- A400754: Row sums of the Riordan array (1/(1-3*x)^2, x/(1-3*x)^3).

Offset 0, canonical program `A400754.P4279432807320805709`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400754 (n : ℕ) : ℤ :=
  A400754.P4279432807320805709.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400754.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400762.P4621046062018386444

`ogf((9+18x-9x^2)/(1-3x-3x^2+9x^3))`
-/

namespace A400762.P4621046062018386444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 18, -9] [1, -3, -3, 9] n

end

end A400762.P4621046062018386444

noncomputable section

/-- A400762: Sum of 3^min(L,R) over all ternary words of length n, where L and R are the lengths of the initial and terminal maximal runs of equal symbols.

Offset 1, canonical program `A400762.P4621046062018386444`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400762 (n : ℕ) : ℤ :=
  A400762.P4621046062018386444.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400762.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400779.P9186177373831134570

`∑{d}[n+1, gcd(n+1, #+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400779.P9186177373831134570
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.gcd (n + 1) (d + 1)

end

end A400779.P9186177373831134570

noncomputable section

/-- A400779: a(n) = Sum_{d|n} gcd(n,d+1).

Offset 1, canonical program `A400779.P9186177373831134570`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, gcd(n+1, #+1)]` (program `A400779.P9186177373831134570`, by `A400779.P9186177373831134570.correct`). Lean does not check the parsing of the name. -/
def A400779 (n : ℕ) : ℤ :=
  (A400779.P9186177373831134570.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, gcd(n+1, #+1)]` (program `A400779.P9186177373831134570`, by `A400779.P9186177373831134570.correct`). Lean does not check the parsing of the name. -/
def A400779.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400796.P792017740949119045

`ogf((x-2x^2+2x^3+2x^4-2x^5+x^6)/(1-2x+x^2-x^5+2x^6-x^7))`
-/

namespace A400796.P792017740949119045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 2, 2, -2, 1] [1, -2, 1, 0, 0, -1, 2, -1] n

end

end A400796.P792017740949119045

noncomputable section

/-- A400796: a(n) = (n^2 + 4*Legendre(n,5))/5.

Offset 0, canonical program `A400796.P792017740949119045`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400796 (n : ℕ) : ℤ :=
  A400796.P792017740949119045.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400796.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400810.P4336047378170428460

`ogf((1+4x+x^2)/(1-3x-15x^2-x^3))`
-/

namespace A400810.P4336047378170428460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 1] [1, -3, -15, -1] n

end

end A400810.P4336047378170428460

noncomputable section

/-- A400810: Size of Type C megastars of star triples in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A400810.P4336047378170428460`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400810 (n : ℕ) : ℤ :=
  A400810.P4336047378170428460.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400810.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400811.P8729234673321828537

`ogf((2+4x)/(1-3x-15x^2-x^3))`
-/

namespace A400811.P8729234673321828537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 4] [1, -3, -15, -1] n

end

end A400811.P8729234673321828537

noncomputable section

/-- A400811: Size of Type A palindromes of star triples in the Spectre aperiodic monotile tiling.

Offset 1, canonical program `A400811.P8729234673321828537`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400811 (n : ℕ) : ℤ :=
  A400811.P8729234673321828537.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400811.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400813.P5761337578629941423

`ogf((18x^3+2x^4)/(1-13x+44x^2-28x^3-5x^4+x^5))`
-/

namespace A400813.P5761337578629941423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 18, 2] [1, -13, 44, -28, -5, 1] n

end

end A400813.P5761337578629941423

noncomputable section

/-- A400813: Number of major star triples in the level-n supertile of the Spectre tiling.

Offset 0, canonical program `A400813.P5761337578629941423`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A400813 (n : ℕ) : ℤ :=
  A400813.P5761337578629941423.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. -/
def A400813.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400814.P8638539661599167848

`ogf((10x^3+6x^4)/(1-13x+44x^2-28x^3-5x^4+x^5))`
-/

namespace A400814.P8638539661599167848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 10, 6] [1, -13, 44, -28, -5, 1] n

end

end A400814.P8638539661599167848

noncomputable section

/-- A400814: Number of minor star triples in the level-n supertile of the Spectre tiling.

Offset 0, canonical program `A400814.P8638539661599167848`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A400814 (n : ℕ) : ℤ :=
  A400814.P8638539661599167848.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A400814.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400823.P229449606631102017

`ogf((10x^3-58x^4-12x^5)/(1-13x+44x^2-28x^3-5x^4+x^5))`
-/

namespace A400823.P229449606631102017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 10, -58, -12] [1, -13, 44, -28, -5, 1] n

end

end A400823.P229449606631102017

noncomputable section

/-- A400823: Number of Type C megastars of generation 1 (single minor star triples, MC(1)) in the level-n supertile of the Spectre tiling.

Offset 0, canonical program `A400823.P229449606631102017`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A400823 (n : ℕ) : ℤ :=
  A400823.P229449606631102017.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. -/
def A400823.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400824.P10042024685050301388

`ogf((6x^3-32x^4-20x^5-2x^6)/(1-13x+44x^2-28x^3-5x^4+x^5))`
-/

namespace A400824.P10042024685050301388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 6, -32, -20, -2] [1, -13, 44, -28, -5, 1] n

end

end A400824.P10042024685050301388

noncomputable section

/-- A400824: Number of Type A palindromes of generation 1 (pairs of major star triples, PA(1)) in the level-n supertile of the Spectre tiling.

Offset 0, canonical program `A400824.P10042024685050301388`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A400824 (n : ℕ) : ℤ :=
  A400824.P10042024685050301388.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 114 terms. -/
def A400824.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400851.P10122007858320249699

`4*a(n-1)+10*a(n-2)` with `a(0)=1, a(1)=2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A400851.P10122007858320249699
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  4 * a (n - 1) + 10 * a (n - 2)

end

end A400851.P10122007858320249699

noncomputable section

/-- A400851: a(n) = 4*a(n-1) + 10*a(n-2), with a(0)=1 and a(1)=2.

Offset 0, canonical program `A400851.P10122007858320249699`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+10*a(n-2)` (program `A400851.P10122007858320249699`, by `A400851.P10122007858320249699.correct`). Lean does not check the parsing of the name. -/
def A400851 (n : ℕ) : ℤ :=
  (A400851.P10122007858320249699.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+10*a(n-2)` (program `A400851.P10122007858320249699`, by `A400851.P10122007858320249699.correct`). Lean does not check the parsing of the name. -/
def A400851.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A400891.P5500432230218377083

`lt[val(val(3*n+2, 2)+1, 2), 1]`
-/

namespace A400891.P5500432230218377083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.valuation (3 * n + 2) 2 + 1) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A400891.P5500432230218377083

noncomputable section

/-- A400891: Numbers k such that the 2-adic valuation of 3*k+2 is even.

Offset 1, canonical program `A400891.P5500432230218377083`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A400891 (n : ℕ) : ℤ :=
  (A400891.P5500432230218377083.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A400891.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400897.P7569650421368593276

`2^(n-val(∑[n]+1, 2))`
-/

namespace A400897.P7569650421368593276
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - (SequenceMachineLib.valuation (∑ j ∈ Finset.range (n + 1), f1 j + 1) 2 : ℤ) : ℤ)

end

end A400897.P7569650421368593276

noncomputable section

/-- A400897: a(n) = denominator(1 - (n^2 - n + 2)/2^n).

Offset 1, canonical program `A400897.P7569650421368593276`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. -/
def A400897 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A400897.P7569650421368593276.a (n - 1))

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 334 terms. -/
def A400897.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A400919.P349381899427335323

`(n+1)*floor((n+1)/3)-∑{#}[floor((n+1)/3)-1, (2*(#+1)+1)*floor((n+1)/(2*(#+1)+1))]`
-/

namespace A400919.P349381899427335323
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 3⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ⌊(n + 1 : ℚ) / 3⌋ - ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 * (k + 1) + 1 : ℤ) * ⌊(n + 1 : ℚ) / (2 * (k + 1) + 1 : ℚ)⌋

end

end A400919.P349381899427335323

noncomputable section

/-- A400919: Sum of the remainders of n modulo the odd numbers 3, 5, ..., 2*floor(n/3)+1.

Offset 1, canonical program `A400919.P349381899427335323`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400919 (n : ℕ) : ℤ :=
  A400919.P349381899427335323.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400919.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400937.P6020951137863311618

`ogf((1+7x+7x^2+3x^3)/(1-2x+2x^3-x^4))`
-/

namespace A400937.P6020951137863311618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 7, 3] [1, -2, 0, 2, -1] n

end

end A400937.P6020951137863311618

noncomputable section

/-- A400937: Squares visited by knight moves on a diagonally numbered Q1 board and always taking the available unvisited square with the shortest distance to the bisecting line of Q1. In the case of a tie, first squares with the larger row index are preferred, second the square with larger column index is preferred. Starting square is labeled 1.

Offset 1, canonical program `A400937.P6020951137863311618`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400937 (n : ℕ) : ℤ :=
  A400937.P6020951137863311618.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400937.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400941.P3048978257207949309

`2*C(2*n, n)-n²-1`
-/

namespace A400941.P3048978257207949309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * Nat.choose (2 * n) n : ℤ) - (n ^ 2 : ℤ) - 1

end

end A400941.P3048978257207949309

noncomputable section

/-- A400941: The number of order-preserving or reversing partial permutations of an n-element set.

Offset 0, canonical program `A400941.P3048978257207949309`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400941 (n : ℕ) : ℤ :=
  A400941.P3048978257207949309.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400941.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400967.P16530172883198578615

`ogf((4-7x+4x^2-3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A400967.P16530172883198578615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -7, 4, -3] [1, -4, 6, -4, 1] n

end

end A400967.P16530172883198578615

noncomputable section

/-- A400967: a(n) is the number of boundary lattice points minus the number of interior lattice points of the regular tetrahedron with vertices (0,0,0), (n,n,0), (n,0,n) and (0,n,n).

Offset 1, canonical program `A400967.P16530172883198578615`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400967 (n : ℕ) : ℤ :=
  A400967.P16530172883198578615.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400967.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400968.P10195912970142873605

`ogf((5-9x-x^2-3x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A400968.P10195912970142873605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -9, -1, -3] [1, -4, 6, -4, 1] n

end

end A400968.P10195912970142873605

noncomputable section

/-- A400968: a(n) is the number of boundary lattice points minus the number of interior lattice points of the octahedron |x| + |y| + |z| <= n.

Offset 1, canonical program `A400968.P10195912970142873605`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400968 (n : ℕ) : ℤ :=
  A400968.P10195912970142873605.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400968.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A400996.P805758818463875474

`ogf((1-5x+5x^2)/(1-6x+8x^2-2x^3))`
-/

namespace A400996.P805758818463875474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 5] [1, -6, 8, -2] n

end

end A400996.P805758818463875474

noncomputable section

/-- A400996: Number of fixed point free involutions in S_{2n} (or perfect matchings on [2n]) which avoid the patterns {123, 231, 321}.

Offset 0, canonical program `A400996.P805758818463875474`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400996 (n : ℕ) : ℤ :=
  A400996.P805758818463875474.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A400996.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401015.P7410585718763402089

`1+((n^3+2*n)/3-1)%9`
-/

namespace A401015.P7410585718763402089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + Int.tmod (SequenceMachineLib.roundAway ((n ^ 3 + 2 * n : ℚ) / 3 - 1)) 9

end

end A401015.P7410585718763402089

noncomputable section

/-- A401015: Digital roots of A006527(n), the number of unit tetrahedra in a regular tetrahedron subdivided into a tetrahedral-octahedral lattice.

Offset 0, canonical program `A401015.P7410585718763402089`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401015 (n : ℕ) : ℤ :=
  A401015.P7410585718763402089.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401015.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401016.P10902171059879580111

`a(n-4)` with `a(0)=1, a(1)=3, a(2)=2, a(3)=4`
-/

namespace A401016.P10902171059879580111
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 2, 4] fun n a =>
  a (n - 4)

end

end A401016.P10902171059879580111

noncomputable section

/-- A401016: Period 4: repeat [1, 3, 2, 4].

Offset 0, canonical program `A401016.P10902171059879580111`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401016.anchor (n : ℕ) : A401016 n = (([1, 3, 2, 4].getD (n % 4) 0 : ℕ) : ℤ)` in `Proof.A401.A401016`. -/
def A401016 (n : ℕ) : ℤ :=
  (A401016.P10902171059879580111.a n : ℤ)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401016.anchor (n : ℕ) : A401016 n = (([1, 3, 2, 4].getD (n % 4) 0 : ℕ) : ℤ)` in `Proof.A401.A401016`. -/
def A401016.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401030.P17939284489485883793

`1-T(n-1,k)*T(n-1,k-1)` with `a(0)=1`
-/

namespace A401030.P17939284489485883793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - SequenceMachineLib.triUp a n * SequenceMachineLib.triUpLeft a n

end

end A401030.P17939284489485883793

noncomputable section

/-- A401030: Triangle read by rows: T(n,0) = T(n,n) = 1, and T(n,k) = NAND(T(n-1,k-1), T(n-1,k)) for 0 < k < n, where NAND is the Boolean logic gate.

Offset 0, canonical program `A401030.P17939284489485883793`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401030 (n : ℕ) : ℤ :=
  A401030.P17939284489485883793.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401030.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401049.P2112441543055830395

`a(n-4)` with `a(0)=1, a(1)=4, a(2)=3, a(3)=2`
-/

namespace A401049.P2112441543055830395
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 3, 2] fun n a =>
  a (n - 4)

end

end A401049.P2112441543055830395

noncomputable section

/-- A401049: Period 4: repeat [1, 4, 3, 2].

Offset 0, canonical program `A401049.P2112441543055830395`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401049.anchor (n : ℕ) : A401049 n = (([1, 4, 3, 2].getD (n % 4) 0 : ℕ) : ℤ)` in `Proof.A401.A401049`. -/
def A401049 (n : ℕ) : ℤ :=
  (A401049.P2112441543055830395.a n : ℤ)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401049.anchor (n : ℕ) : A401049 n = (([1, 4, 3, 2].getD (n % 4) 0 : ℕ) : ℤ)` in `Proof.A401.A401049`. -/
def A401049.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401073.P2485690032411973571

`(3^n-2^(n+1)+1)*(2*4^n-3*3^n+1)/2`
-/

namespace A401073.P2485690032411973571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((3 ^ n : ℤ) - (2 ^ (n + 1) : ℤ) + 1) * ((2 * 4 ^ n : ℤ) - (3 * 3 ^ n : ℤ) + 1) : ℚ) / 2

end

end A401073.P2485690032411973571

noncomputable section

/-- A401073: Number of n X n (0,1)-matrices of rank 2 over the real numbers.

Offset 0, canonical program `A401073.P2485690032411973571`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401073 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A401073.P2485690032411973571.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401073.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401100.P2223803039464972030

`a(n-1)+floor(a(n-1)+(a(n-1)+1)/2)` with `a(0)=1`
-/

namespace A401100.P2223803039464972030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ⌊(a (n - 1) : ℚ) + (a (n - 1) + 1 : ℚ) / 2⌋

end

end A401100.P2223803039464972030

noncomputable section

/-- A401100: a(0) = 1, thereafter a(n+1) = ceiling(5*a(n)/2).

Offset 0, canonical program `A401100.P2223803039464972030`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 252 terms. -/
def A401100 (n : ℕ) : ℤ :=
  A401100.P2223803039464972030.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 252 terms. -/
def A401100.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401128.P13691097860066135088

`(n+1)!*C((n+2)²-2, n)`
-/

namespace A401128.P13691097860066135088
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) * Nat.choose (((n + 2) ^ 2 : ℤ) - 2).toNat n

end

end A401128.P13691097860066135088

noncomputable section

/-- A401128: Number of ways to give each of n cars an ordered pair of (not necessarily distinct) spots in [n] so that all cars park, where each car in turn takes its first choice if free, else its second choice if free, else the first free spot after its second choice.

Offset 1, canonical program `A401128.P13691097860066135088`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401128 (n : ℕ) : ℤ :=
  (A401128.P13691097860066135088.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401128.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401139.P12278537050696209364

`a(n-6)` with `a(0)=1, a(1)=6, a(2)=5, a(3)=4, a(4)=3, a(5)=2`
-/

namespace A401139.P12278537050696209364
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 5, 4, 3, 2] fun n a =>
  a (n - 6)

end

end A401139.P12278537050696209364

noncomputable section

/-- A401139: Period 6: repeat [1, 6, 5, 4, 3, 2].

Offset 0, canonical program `A401139.P12278537050696209364`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401139.anchor (n : ℕ) : A401139 n = (([1, 6, 5, 4, 3, 2].getD (n % 6) 0 : ℕ) : ℤ)` in `Proof.A401.A401139`. -/
def A401139 (n : ℕ) : ℤ :=
  (A401139.P12278537050696209364.a n : ℤ)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401139.anchor (n : ℕ) : A401139 n = (([1, 6, 5, 4, 3, 2].getD (n % 6) 0 : ℕ) : ℤ)` in `Proof.A401.A401139`. -/
def A401139.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401168.P8630398711621748517

`floor(log(2+sqrt(3))*(2*(n+1)²+2*(n+1)+1/2))+1`
-/

namespace A401168.P8630398711621748517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.log (2 + Real.sqrt (3 : ℝ)) * ((2 * (n + 1) ^ 2 + 2 * (n + 1) : ℚ) + (1 : ℚ) / 2 : ℝ)⌋ + 1

end

end A401168.P8630398711621748517

noncomputable section

/-- A401168: a(n) = least k such that 2*x^k/(1 + x^(2*k)) < 1/2, where x = u/(u+1) and u = 2*n*(n+1).

Offset 1, canonical program `A401168.P8630398711621748517`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401168 (n : ℕ) : ℤ :=
  A401168.P8630398711621748517.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401168.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401186.P18360977751011296750

`∑{#}[n, C(n, #)*(2^#-1)^(n-#)*2^C(n-#, 2)]`
-/

namespace A401186.P18360977751011296750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℚ) * ((2 ^ k : ℤ) - 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (2 ^ Nat.choose ((n : ℤ) - (k : ℤ)).toNat 2 : ℚ)

end

end A401186.P18360977751011296750

noncomputable section

/-- A401186: Total number of maximal independent vertex sets in all labeled graphs on n vertices.

Offset 0, canonical program `A401186.P18360977751011296750`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401186 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A401186.P18360977751011296750.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401186.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401213.P15491154047137647949

`∑{#}[n-1, C(n+1, #+2)*(#+2)!*2^(C(n+1, 2)-(#+2))]`
-/

namespace A401213.P15491154047137647949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose (n + 1) (k + 2) * Nat.factorial (k + 2) : ℚ) * (2 : ℚ) ^ ((Nat.choose (n + 1) 2 : ℤ) - (k + 2 : ℤ) : ℤ)

end

end A401213.P15491154047137647949

noncomputable section

/-- A401213: Total number of undirected paths in all labeled graphs on n vertices, singleton paths excluded.

Offset 1, canonical program `A401213.P15491154047137647949`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401213 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A401213.P15491154047137647949.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401213.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401285.P5416181889790433157

`ogf((1+2x+2x^2+4x^3)/(1-x-17x^2+17x^3+16x^4-16x^5))`
-/

namespace A401285.P5416181889790433157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2, 4] [1, -1, -17, 17, 16, -16] n

end

end A401285.P5416181889790433157

noncomputable section

/-- A401285: Number of nonempty convex vertex sets in the n X n black bishop graph.

Offset 1, canonical program `A401285.P5416181889790433157`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401285 (n : ℕ) : ℤ :=
  A401285.P5416181889790433157.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401285.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401286.P5127906433872831723

`ogf((3+6x)/(1-x-17x^2+17x^3+16x^4-16x^5))`
-/

namespace A401286.P5127906433872831723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 6] [1, -1, -17, 17, 16, -16] n

end

end A401286.P5127906433872831723

noncomputable section

/-- A401286: Number of nonempty convex vertex sets in the n X n white bishop graph.

Offset 2, canonical program `A401286.P5127906433872831723`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401286 (n : ℕ) : ℤ :=
  A401286.P5127906433872831723.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401286.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401287.P8822088424589170709

`ogf((3+2x+12x^3+7x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A401287.P8822088424589170709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 2, 0, 12, 7] [1, -1, -2, 2, 1, -1] n

end

end A401287.P8822088424589170709

noncomputable section

/-- A401287: Number of nonempty convex vertex sets in the n-antiprism graph.

Offset 0, canonical program `A401287.P8822088424589170709`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401287 (n : ℕ) : ℤ :=
  A401287.P8822088424589170709.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401287.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401290.P703092348156814821

`∑[∑[2*(a(n-2)+1)]]` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A401290.P703092348156814821
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 1] fun n f2 =>
  2 * (f2 (n - 2) + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A401290.P703092348156814821

noncomputable section

/-- A401290: Number of green squares after n unfoldings in the edge-memory unfolding array.

Offset 0, canonical program `A401290.P703092348156814821`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 657 terms. -/
def A401290 (n : ℕ) : ℤ :=
  (A401290.P703092348156814821.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 657 terms. -/
def A401290.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401319.P13611396181971625925

`ogf((1-2x-4x^2+x^3)/(1-3x-4x^2+3x^3))`
-/

namespace A401319.P13611396181971625925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, -4, 1] [1, -3, -4, 3] n

end

end A401319.P13611396181971625925

noncomputable section

/-- A401319: Number of fixed point free involutions in S_{2n} (or perfect matchings on [2n]) which avoid the patterns {123, 132, 213, 321}.

Offset 0, canonical program `A401319.P13611396181971625925`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401319 (n : ℕ) : ℤ :=
  A401319.P13611396181971625925.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401319.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401322.P4604723258233653957

`ogf((1-5x+10x^2-10x^3+5x^4-x^5)/(1-6x-x^2-21x^3+4x^4-x^5))`
-/

namespace A401322.P4604723258233653957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 10, -10, 5, -1] [1, -6, -1, -21, 4, -1] n

end

end A401322.P4604723258233653957

noncomputable section

/-- A401322: a(0) = 1; a(n) = Sum_{k=1..n} k^4 * a(n-k).

Offset 0, canonical program `A401322.P4604723258233653957`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401322 (n : ℕ) : ℤ :=
  A401322.P4604723258233653957.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401322.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401326.P10878083692373474108

`10*a(n-1)+10*a(n-2)` with `a(0)=1, a(1)=5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401326.P10878083692373474108
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  10 * a (n - 1) + 10 * a (n - 2)

end

end A401326.P10878083692373474108

noncomputable section

/-- A401326: a(n) = 10*a(n-1) + 10*a(n-2), with a(0)=1 and a(1)=5.

Offset 0, canonical program `A401326.P10878083692373474108`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+10*a(n-2)` (program `A401326.P10878083692373474108`, by `A401326.P10878083692373474108.correct`). Lean does not check the parsing of the name. -/
def A401326 (n : ℕ) : ℤ :=
  (A401326.P10878083692373474108.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)+10*a(n-2)` (program `A401326.P10878083692373474108`, by `A401326.P10878083692373474108.correct`). Lean does not check the parsing of the name. -/
def A401326.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401333.P17117519175383938811

`ogf((10x+x^2+6x^3+3x^4)/(1-x-x^4+x^5))`
-/

namespace A401333.P17117519175383938811
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 10, 1, 6, 3] [1, -1, 0, 0, -1, 1] n

end

end A401333.P17117519175383938811

noncomputable section

/-- A401333: Numbers k such that the units digit of 5*k equals the tens digit of k^5.

Offset 1, canonical program `A401333.P17117519175383938811`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401333 (n : ℕ) : ℤ :=
  A401333.P17117519175383938811.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401333.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401334.P3067401415217798496

`a(n-a(n-1))+a(n-a(n-2))-(-1)^(n+1)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=3, a(4)=3, a(5)=3, a(6)=5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401334.P3067401415217798496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3, 3, 3, 3, 5] fun n a =>
  a ((n : ℤ) - a (n - 1)).toNat + a ((n : ℤ) - a (n - 2)).toNat - (-1) ^ (n + 1)

end

end A401334.P3067401415217798496

noncomputable section

/-- A401334: Multi-arch perturbed Hofstadter Q-sequence: a(n) = a(n-a(n-1)) + a(n-a(n-2)) - (-1)^n for n >= 8, with (a(1),...,a(7)) = (1,1,3,3,3,3,5).

Offset 1, canonical program `A401334.P3067401415217798496`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(n-a(n-2))-(-1)^(n+1)` (program `A401334.P3067401415217798496`, by `A401334.P3067401415217798496.correct`). Lean does not check the parsing of the name. -/
def A401334 (n : ℕ) : ℤ :=
  A401334.P3067401415217798496.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-a(n-1))+a(n-a(n-2))-(-1)^(n+1)` (program `A401334.P3067401415217798496`, by `A401334.P3067401415217798496.correct`). Lean does not check the parsing of the name. -/
def A401334.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401342.P18093636600124100267

`ogf((x-2x^2+x^3-x^4)/(1-3x+x^2+2x^3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401342.P18093636600124100267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, 1, -1] [1, -3, 1, 2] n

end

end A401342.P18093636600124100267

noncomputable section

/-- A401342: Expansion of g.f. x*(1 - 2*x + x^2 - x^3)/((1 - x - x^2)*(1 - 2*x)).

Offset 0, canonical program `A401342.P18093636600124100267`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-2x^2+x^3-x^4)/(1-3x+x^2+2x^3))` (program `A401342.P18093636600124100267`, by `A401342.P18093636600124100267.correct`). Lean does not check the parsing of the name. -/
def A401342 (n : ℕ) : ℤ :=
  A401342.P18093636600124100267.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((x-2x^2+x^3-x^4)/(1-3x+x^2+2x^3))` (program `A401342.P18093636600124100267`, by `A401342.P18093636600124100267.correct`). Lean does not check the parsing of the name. -/
def A401342.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401353.P18396123081076887795

`a(n-6)` with `a(0)=1, a(1)=5, a(2)=3, a(3)=6, a(4)=2, a(5)=4`
-/

namespace A401353.P18396123081076887795
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5, 3, 6, 2, 4] fun n a =>
  a (n - 6)

end

end A401353.P18396123081076887795

noncomputable section

/-- A401353: Period 6: repeat [1, 5, 3, 6, 2, 4].

Offset 0, canonical program `A401353.P18396123081076887795`. Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401353.anchor (n : ℕ) : A401353 n = (([1, 5, 3, 6, 2, 4].getD (n % 6) 0 : ℕ) : ℤ)` in `Proof.A401.A401353`. -/
def A401353 (n : ℕ) : ℤ :=
  (A401353.P18396123081076887795.a n : ℤ)

end

/-- Verified: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A401353.anchor (n : ℕ) : A401353 n = (([1, 5, 3, 6, 2, 4].getD (n % 6) 0 : ℕ) : ℤ)` in `Proof.A401.A401353`. -/
def A401353.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401409.P8439132667654787690

`∑[n]%2-a(floor(n/2))` with `a(0)=0`
-/

namespace A401409.P8439132667654787690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) % 2 : ℕ) : ℤ) - a ⌊(n : ℚ) / 2⌋.toNat

end

end A401409.P8439132667654787690

noncomputable section

/-- A401409: Partial sums of A209615.

Offset 0, canonical program `A401409.P8439132667654787690`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401409 (n : ℕ) : ℤ :=
  A401409.P8439132667654787690.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401409.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401440.P6411383068263172873

`col(n)+1+(row(n)-col(n))*C(col(n)+1, 3)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401440.P6411383068263172873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (Nat.choose (SequenceMachineLib.triCol n + 1) 3 : ℤ)

end

end A401440.P6411383068263172873

noncomputable section

/-- A401440: Square array A(n,k) = n + 1 + k*binomial(n+1,3), n >= 0, k >= 0, read by antidiagonals: A(n,k) is the sum of row n of the generalized Rascal triangle with entries 1 + k*m*(n-m).

Offset 0, canonical program `A401440.P6411383068263172873`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)+1+(row(n)-col(n))*C(col(n)+1, 3)` (program `A401440.P6411383068263172873`, by `A401440.P6411383068263172873.correct`). Lean does not check the parsing of the name. -/
def A401440 (n : ℕ) : ℤ :=
  A401440.P6411383068263172873.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `col(n)+1+(row(n)-col(n))*C(col(n)+1, 3)` (program `A401440.P6411383068263172873`, by `A401440.P6411383068263172873.correct`). Lean does not check the parsing of the name. -/
def A401440.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401502.P13268597667660539485

`(row(n)+col(n)-1)*(T(n-1,k-1)+2*T(n-1,k)-(row(n)+col(n)-2)*T(n-2,k))` with `a(0)=1`
-/

namespace A401502.P13268597667660539485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - 1) * (SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp a n - ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - 2) * SequenceMachineLib.triUp2 a n)

end

end A401502.P13268597667660539485

noncomputable section

/-- A401502: Triangle read by rows: T(n, k) is the number of partitions of the set {1, 2, ..., n+k} into k nonempty lists, such that the smallest element of each list is not in the initial position. The lists themselves are unordered.

Offset 0, canonical program `A401502.P13268597667660539485`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401502 (n : ℕ) : ℤ :=
  A401502.P13268597667660539485.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401502.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401544.P3111510912022119941

`ogf((2-2x^2-4x^3)/(1-2x))`
-/

namespace A401544.P3111510912022119941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -2, -4] [1, -2] n

end

end A401544.P3111510912022119941

noncomputable section

/-- A401544: Numbers k such that the alternating group A_k does not contain an element of order k.

Offset 1, canonical program `A401544.P3111510912022119941`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401544 (n : ℕ) : ℤ :=
  A401544.P3111510912022119941.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401544.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401630.P6728416802248949244

`2*n!*(C(n+2, 3)+C(n+1, 3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401630.P6728416802248949244
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.factorial n * (Nat.choose (n + 2) 3 + Nat.choose (n + 1) 3)

end

end A401630.P6728416802248949244

noncomputable section

/-- A401630: a(n) = 2*(n - 1)!*(binomial(n+1, 3) + binomial(n, 3)).

Offset 1, canonical program `A401630.P6728416802248949244`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n!*(C(n+2, 3)+C(n+1, 3))` (program `A401630.P6728416802248949244`, by `A401630.P6728416802248949244.correct`). Lean does not check the parsing of the name. -/
def A401630 (n : ℕ) : ℤ :=
  (A401630.P6728416802248949244.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n!*(C(n+2, 3)+C(n+1, 3))` (program `A401630.P6728416802248949244`, by `A401630.P6728416802248949244.correct`). Lean does not check the parsing of the name. -/
def A401630.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401631.P14960753704261418217

`2*(n+1)^n*(C(n+2, 3)+C(n+1, 3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401631.P14960753704261418217
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1) ^ n * (Nat.choose (n + 2) 3 + Nat.choose (n + 1) 3)

end

end A401631.P14960753704261418217

noncomputable section

/-- A401631: a(n) = 2*n^(n-1)*(binomial(n+1, 3) + binomial(n, 3)).

Offset 1, canonical program `A401631.P14960753704261418217`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)^n*(C(n+2, 3)+C(n+1, 3))` (program `A401631.P14960753704261418217`, by `A401631.P14960753704261418217.correct`). Lean does not check the parsing of the name. -/
def A401631 (n : ℕ) : ℤ :=
  (A401631.P14960753704261418217.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*(n+1)^n*(C(n+2, 3)+C(n+1, 3))` (program `A401631.P14960753704261418217`, by `A401631.P14960753704261418217.correct`). Lean does not check the parsing of the name. -/
def A401631.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401632.P1718268542620924112

`2*((n+1)^n-n!)*(C(n+2, 3)+C(n+1, 3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401632.P1718268542620924112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (((n + 1) ^ n : ℤ) - (Nat.factorial n : ℤ)) * (Nat.choose (n + 2) 3 + Nat.choose (n + 1) 3 : ℤ)

end

end A401632.P1718268542620924112

noncomputable section

/-- A401632: a(n) = 2*(n^(n-1) - (n-1)!)*(binomial(n+1,3) + binomial(n,3)).

Offset 1, canonical program `A401632.P1718268542620924112`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*((n+1)^n-n!)*(C(n+2, 3)+C(n+1, 3))` (program `A401632.P1718268542620924112`, by `A401632.P1718268542620924112.correct`). Lean does not check the parsing of the name. -/
def A401632 (n : ℕ) : ℤ :=
  A401632.P1718268542620924112.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*((n+1)^n-n!)*(C(n+2, 3)+C(n+1, 3))` (program `A401632.P1718268542620924112`, by `A401632.P1718268542620924112.correct`). Lean does not check the parsing of the name. -/
def A401632.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401634.P15283331767510288020

`(n+4)*2^(2*(n+1)-3)-2*(2*(n+1))!/(n!*(n+2)!)`
-/

namespace A401634.P15283331767510288020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 4 : ℚ) * (2 : ℚ) ^ ((2 * (n + 1) : ℤ) - 3 : ℤ) - (2 * Nat.factorial (2 * (n + 1)) : ℚ) / (Nat.factorial n * Nat.factorial (n + 2) : ℚ)

end

end A401634.P15283331767510288020

noncomputable section

/-- A401634: a(n) = 2*Sum_{i=1..n-1} Sum_{1<=j<k<=n} abs(i-k)*binomial(i+j-2, i-1)*binomial(2*n-i-k-1, n-i-1).

Offset 1, canonical program `A401634.P15283331767510288020`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401634 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A401634.P15283331767510288020.a (n - 1))

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401634.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401646.P16906461587033293892

`a(n-1)+(n+2)*C(2*n-2, n-1)/(2*n)` with `a(0)=0, a(1)=1`
-/

namespace A401646.P16906461587033293892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + ((n + 2) * Nat.choose ((2 * n : ℤ) - 2).toNat ((n : ℤ) - 1).toNat : ℚ) / (2 * n : ℚ)

end

end A401646.P16906461587033293892

noncomputable section

/-- A401646: Total number of symmetric peaks over all Dyck paths of semilength n.

Offset 0, canonical program `A401646.P16906461587033293892`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401646 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A401646.P16906461587033293892.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401646.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401652.P3344191888107403541

`ogf((1+2x+x^2-5x^3+3x^5)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A401652.P3344191888107403541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1, -5, 0, 3] [1, -1, -2, 2, 1, -1] n

end

end A401652.P3344191888107403541

noncomputable section

/-- A401652: a(1) = 1; for n > 1: if a(n-1) is odd, a(n) = a(n-1) + n else a(n) = a(n-1) - 1.

Offset 1, canonical program `A401652.P3344191888107403541`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401652 (n : ℕ) : ℤ :=
  A401652.P3344191888107403541.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401652.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401672.P2395759396547144328

`(row(n)+1)²+(col(n)+1)²+(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401672.P2395759396547144328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1) ^ 2 + (SequenceMachineLib.triCol n + 1) ^ 2 + (SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triCol n + 1) + (SequenceMachineLib.triRow n + 1) + (SequenceMachineLib.triCol n + 1)

end

end A401672.P2395759396547144328

noncomputable section

/-- A401672: Triangle read by rows: T(n,k) = n^2 + k^2 + n*k + n + k, 1 <= k <= n.

Offset 1, canonical program `A401672.P2395759396547144328`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)²+(col(n)+1)²+(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1` (program `A401672.P2395759396547144328`, by `A401672.P2395759396547144328.correct`). Lean does not check the parsing of the name. -/
def A401672 (n : ℕ) : ℤ :=
  (A401672.P2395759396547144328.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)²+(col(n)+1)²+(row(n)+1)*(col(n)+1)+row(n)+1+col(n)+1` (program `A401672.P2395759396547144328`, by `A401672.P2395759396547144328.correct`). Lean does not check the parsing of the name. -/
def A401672.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401684.P18068522790163831520

`36*(n+1)-22`
-/

namespace A401684.P18068522790163831520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (36 * (n + 1) : ℤ) - 22

end

end A401684.P18068522790163831520

noncomputable section

/-- A401684: Number of lattice points on the complete edge skeleton of a stella octangula.

Offset 1, canonical program `A401684.P18068522790163831520`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401684 (n : ℕ) : ℤ :=
  A401684.P18068522790163831520.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401684.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401685.P3680863487555396756

`(row(n)+1)*2^col(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401685.P3680863487555396756
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n + 1) * 2 ^ SequenceMachineLib.triCol n

end

end A401685.P3680863487555396756

noncomputable section

/-- A401685: Triangle read by rows: T(n, k) = (n + 1)*2^k, with k = 0..n.

Offset 0, canonical program `A401685.P3680863487555396756`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)*2^col(n)` (program `A401685.P3680863487555396756`, by `A401685.P3680863487555396756.correct`). Lean does not check the parsing of the name. -/
def A401685 (n : ℕ) : ℤ :=
  (A401685.P3680863487555396756.a n : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(row(n)+1)*2^col(n)` (program `A401685.P3680863487555396756`, by `A401685.P3680863487555396756.correct`). Lean does not check the parsing of the name. -/
def A401685.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401691.P17787563694097089103

`3*(3^n+1)*a(n-1)` with `a(0)=1`
-/

namespace A401691.P17787563694097089103
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * (3 ^ n + 1) * a (n - 1)

end

end A401691.P17787563694097089103

noncomputable section

/-- A401691: Number of stabilizer states on n qutrits.

Offset 0, canonical program `A401691.P17787563694097089103`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401691 (n : ℕ) : ℤ :=
  (A401691.P17787563694097089103.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401691.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401793.P6260511223612873365

`ogf((1+10x+30x^2+14x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A401793.P6260511223612873365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 30, 14, 1] [1, -5, 10, -10, 5, -1] n

end

end A401793.P6260511223612873365

noncomputable section

/-- A401793: Number of nonempty convex vertex sets in the n X n king graph.

Offset 1, canonical program `A401793.P6260511223612873365`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401793 (n : ℕ) : ℤ :=
  A401793.P6260511223612873365.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401793.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401799.P187161845506511648

`((n+3)²+3*(n+3)+8)*2^n-((n+3)^3-(n+3)²+2*(n+3)+1)`
-/

namespace A401799.P187161845506511648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 3) ^ 2 + 3 * (n + 3) + 8) * 2 ^ n : ℤ) - (((n + 3) ^ 3 : ℤ) - ((n + 3) ^ 2 : ℤ) + (2 * (n + 3) : ℤ) + 1)

end

end A401799.P187161845506511648

noncomputable section

/-- A401799: Number of nonempty convex vertex sets in the n-tetrahedral (Johnson) graph.

Offset 3, canonical program `A401799.P187161845506511648`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401799 (n : ℕ) : ℤ :=
  A401799.P187161845506511648.a (n - 3)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401799.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401810.P2124990812794064976

`ogf((1-17x+4x^2)/(1-19x+19x^2-x^3))`
-/

namespace A401810.P2124990812794064976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -17, 4] [1, -19, 19, -1] n

end

end A401810.P2124990812794064976

noncomputable section

/-- A401810: Indices of records of A401756.

Offset 1, canonical program `A401810.P2124990812794064976`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401810 (n : ℕ) : ℤ :=
  A401810.P2124990812794064976.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401810.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401835.P17248720573798008113

`ogf((1+6x+21x^2+45x^3+61x^4+42x^5+19x^6+4x^7)/(1-2x+x^2))`
-/

namespace A401835.P17248720573798008113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 21, 45, 61, 42, 19, 4] [1, -2, 1] n

end

end A401835.P17248720573798008113

noncomputable section

/-- A401835: Number of different amounts that can be paid with exactly n euro coins (1, 2, 5, 10, 20, 50 cents, 1 and 2 euros).

Offset 0, canonical program `A401835.P17248720573798008113`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401835 (n : ℕ) : ℤ :=
  A401835.P17248720573798008113.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401835.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401865.P12721619246955359550

`∑{d}[n+1, floor(sqrt(#-1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401865.P12721619246955359550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.sqrt ((d : ℤ) - 1)

end

end A401865.P12721619246955359550

noncomputable section

/-- A401865: a(n) = Sum_{d|n} floor(sqrt(d-1)).

Offset 1, canonical program `A401865.P12721619246955359550`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, floor(sqrt(#-1))]` (program `A401865.P12721619246955359550`, by `A401865.P12721619246955359550.correct`). Lean does not check the parsing of the name. -/
def A401865 (n : ℕ) : ℤ :=
  A401865.P12721619246955359550.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, floor(sqrt(#-1))]` (program `A401865.P12721619246955359550`, by `A401865.P12721619246955359550.correct`). Lean does not check the parsing of the name. -/
def A401865.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401866.P13289494668405408960

`∑{d}[n+1, #*floor(sqrt(#-1))]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A401866.P13289494668405408960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * Int.sqrt ((d : ℤ) - 1)

end

end A401866.P13289494668405408960

noncomputable section

/-- A401866: a(n) = Sum_{d|n} d * floor(sqrt(d-1)).

Offset 1, canonical program `A401866.P13289494668405408960`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #*floor(sqrt(#-1))]` (program `A401866.P13289494668405408960`, by `A401866.P13289494668405408960.correct`). Lean does not check the parsing of the name. -/
def A401866 (n : ℕ) : ℤ :=
  A401866.P13289494668405408960.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{d}[n+1, #*floor(sqrt(#-1))]` (program `A401866.P13289494668405408960`, by `A401866.P13289494668405408960.correct`). Lean does not check the parsing of the name. -/
def A401866.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A401876.P8904908687886869579

`ogf((x-4x^2+9x^3-10x^4+109x^5)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A401876.P8904908687886869579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, 9, -10, 109] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A401876.P8904908687886869579

noncomputable section

/-- A401876: Number of induced cubes in the Kneser graph KG(n,2).

Offset 1, canonical program `A401876.P8904908687886869579`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401876 (n : ℕ) : ℤ :=
  A401876.P8904908687886869579.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401876.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401882.P11654271041659263515

`2*a(n-1)-a(n-2)+6*a(n-4)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=2`
-/

namespace A401882.P11654271041659263515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 2] fun n a =>
  2 * a (n - 1) - a (n - 2) + 6 * a (n - 4)

end

end A401882.P11654271041659263515

noncomputable section

/-- A401882: Rational part of x(n), where x(1) = 1, x(2) = 2 and x(n) = x(n-1) + sqrt(6)*x(n-2).

Offset 1, canonical program `A401882.P11654271041659263515`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401882 (n : ℕ) : ℤ :=
  A401882.P11654271041659263515.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401882.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401883.P8937031268553647433

`2*a(n-1)-a(n-2)+6*a(n-4)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=3`
-/

namespace A401883.P8937031268553647433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1, 3] fun n a =>
  2 * a (n - 1) - a (n - 2) + 6 * a (n - 4)

end

end A401883.P8937031268553647433

noncomputable section

/-- A401883: Coefficient of sqrt(6) in x(n), where x(1) = 1, x(2) = 2 and x(n) = x(n-1) + sqrt(6)*x(n-2).

Offset 1, canonical program `A401883.P8937031268553647433`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401883 (n : ℕ) : ℤ :=
  A401883.P8937031268553647433.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401883.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401941.P2048066233153413981

`ogf((2x-4x^2+5x^3-3x^4+2x^5-x^9+3x^10-2x^11-2x^12+3x^13+4x^14-4x^15)/(1-5x+9x^2-7x^3+2x^4))`
-/

namespace A401941.P2048066233153413981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -4, 5, -3, 2, 0, 0, 0, -1, 3, -2, -2, 3, 4, -4] [1, -5, 9, -7, 2] n

end

end A401941.P2048066233153413981

noncomputable section

/-- A401941: Largest m such that one defective in an m-item set and one in a disjoint 7-item set can always be identified in at most n adaptive tests, each returning the number of defectives in a selected subset (0 if no positive m is feasible).

Offset 2, canonical program `A401941.P2048066233153413981`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401941 (n : ℕ) : ℤ :=
  A401941.P2048066233153413981.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401941.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401942.P262636704600290227

`ogf((x+x^2+3x^5+2x^6+x^7-5x^8+3x^9+3x^10+7x^11-x^12-x^13-x^14-3x^15+2x^16)/(1-4x+5x^2-3x^3+4x^4-5x^5+2x^6))`
-/

namespace A401942.P262636704600290227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 0, 0, 3, 2, 1, -5, 3, 3, 7, -1, -1, -1, -3, 2] [1, -4, 5, -3, 4, -5, 2] n

end

end A401942.P262636704600290227

noncomputable section

/-- A401942: Largest m such that one defective in an m-item set and one in a disjoint 8-item set can always be identified in at most n adaptive tests, each returning the number of defectives in a selected subset (0 if no positive m is feasible).

Offset 2, canonical program `A401942.P262636704600290227`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401942 (n : ℕ) : ℤ :=
  A401942.P262636704600290227.a (n - 2)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401942.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401953.P11526694948262770859

`ogf((1-13x-6x^2)/(1-15x-24x^2))`
-/

namespace A401953.P11526694948262770859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -13, -6] [1, -15, -24] n

end

end A401953.P11526694948262770859

noncomputable section

/-- A401953: Number of words of length 4*n over the alphabet [4] such that c(2) = c(3) = c(4), any prefix satisfies c(1) >= c(2), c(1) >= c(3), c(2) >= c(4), c(3) >= c(4), and (c(1) - c(4)) <= 2. Here c(i) is the number of occurrences of the letter i.

Offset 0, canonical program `A401953.P11526694948262770859`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401953 (n : ℕ) : ℤ :=
  A401953.P11526694948262770859.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401953.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401964.P10035881465254829424

`ogf((1+3x-4x^2-x^3+2x^4)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A401964.P10035881465254829424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, -4, -1, 2] [1, -1, -2, 2, 1, -1] n

end

end A401964.P10035881465254829424

noncomputable section

/-- A401964: a(n) with a(1) = 1, a(2*n) = a(2*n-1) + (2*n+1) and a(2*n+1) = a(2*n) - (n+1).

Offset 1, canonical program `A401964.P10035881465254829424`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401964 (n : ℕ) : ℤ :=
  A401964.P10035881465254829424.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A401964.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A401984.P10170782051611890604

`T(n-1,k-1)-(T(n-2,k)+2*(T(n-2,k)+T(n-1,k)))` with `a(0)=1`
-/

namespace A401984.P10170782051611890604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp2 a n + 2 * (SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp a n))

end

end A401984.P10170782051611890604

noncomputable section

/-- A401984: Triangle read by rows: Riordan array ( 1/(1 + 2*x + 3*x^2), x/(1 + 2*x + 3*x^2) ).

Offset 0, canonical program `A401984.P10170782051611890604`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401984 (n : ℕ) : ℤ :=
  A401984.P10170782051611890604.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A401984.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A401985.P6740903989099232752

`T(n-1,k-1)+3*T(n-1,k+1)+2*T(n-1,k)` with `a(0)=1`
-/

namespace A401985.P6740903989099232752
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + 3 * SequenceMachineLib.triUpRight a n + 2 * SequenceMachineLib.triUp a n

end

end A401985.P6740903989099232752

noncomputable section

/-- A401985: Triangle read by rows: Riordan array ( (1 - 2*x - sqrt(1 - 4*x - 8*x^2))/(6*x^2), (1 - 2*x - sqrt(1 - 4*x - 8*x^2))/(6*x) ).

Offset 0, canonical program `A401985.P6740903989099232752`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A401985 (n : ℕ) : ℤ :=
  (A401985.P6740903989099232752.a n : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9870 terms. -/
def A401985.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402062.P8818315172926567454

`ogf((1+x+x^2+x^3)/(1-x-2x^2+2x^3))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402062.P8818315172926567454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 1] [1, -1, -2, 2] n

end

end A402062.P8818315172926567454

noncomputable section

/-- A402062: Expansion of g.f. (1 + x)*(1 + x^2)/((1 - x)*(1 - 2*x^2)).

Offset 0, canonical program `A402062.P8818315172926567454`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2+x^3)/(1-x-2x^2+2x^3))` (program `A402062.P8818315172926567454`, by `A402062.P8818315172926567454.correct`). Lean does not check the parsing of the name. -/
def A402062 (n : ℕ) : ℤ :=
  A402062.P8818315172926567454.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x+x^2+x^3)/(1-x-2x^2+2x^3))` (program `A402062.P8818315172926567454`, by `A402062.P8818315172926567454.correct`). Lean does not check the parsing of the name. -/
def A402062.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A402101.P3935774032216181146

`floor(n/4)-max(8, floor((n+1)/3))+9`
-/

namespace A402101.P3935774032216181146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 4⌋ - max (8 : ℤ) ⌊(n + 1 : ℚ) / 3⌋ + 9

end

end A402101.P3935774032216181146

noncomputable section

/-- A402101: Number of ways to earn a score of 1.5*n on the AMC 10 or AMC 12, distinct up to the number of questions answered correctly, left blank, or answered incorrectly. See comments.

Offset 0, canonical program `A402101.P3935774032216181146`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402101 (n : ℕ) : ℤ :=
  A402101.P3935774032216181146.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402101.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402225.P5499991969445636342

`ogf((x+8x^2+11x^3+32x^4+11x^5+8x^6+x^7)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`
-/

namespace A402225.P5499991969445636342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 8, 11, 32, 11, 8, 1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] n

end

end A402225.P5499991969445636342

noncomputable section

/-- A402225: Generalized polyoctahedral numbers: k^2*(3*k^2 - 4*k + 2), k = 0, +-1, +-2, +-3, ...

Offset 0, canonical program `A402225.P5499991969445636342`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402225 (n : ℕ) : ℤ :=
  A402225.P5499991969445636342.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402225.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402293.P4556086353451179629

`max(n+1, 3*n-4)`
-/

namespace A402293.P4556086353451179629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (n + 1 : ℤ) ((3 * n : ℤ) - 4)

end

end A402293.P4556086353451179629

noncomputable section

/-- A402293: Maximum number of regions that can be formed in the plane by drawing n non-overlapping circles.

Offset 0, canonical program `A402293.P4556086353451179629`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402293 (n : ℕ) : ℤ :=
  A402293.P4556086353451179629.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402293.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402344.P208590835977652740

`ogf((1+5x+11x^2+3x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A402344.P208590835977652740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 11, 3] [1, -1, -2, 2, 1, -1] n

end

end A402344.P208590835977652740

noncomputable section

/-- A402344: Numbers k such that 10*k+6 or 10*k+4 is the square of a number ending in 4 or 8, respectively.

Offset 1, canonical program `A402344.P208590835977652740`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402344 (n : ℕ) : ℤ :=
  A402344.P208590835977652740.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402344.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402350.P6841844373520430924

`a(n-4)+2` with `a(0)=3, a(1)=2, a(2)=4, a(3)=2`
-/

namespace A402350.P6841844373520430924
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 2, 4, 2] fun n a =>
  a (n - 4) + 2

end

end A402350.P6841844373520430924

noncomputable section

/-- A402350: The minimum number of trapezoids into which a regular n-gon can be divided.

Offset 3, canonical program `A402350.P6841844373520430924`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A402350 (n : ℕ) : ℤ :=
  (A402350.P6841844373520430924.a (n - 3) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A402350.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A402380.P10968575607552383000

`ogf((1-2x+x^2)/(1-6x+6x^2-2x^3))`
-/

namespace A402380.P10968575607552383000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -6, 6, -2] n

end

end A402380.P10968575607552383000

noncomputable section

/-- A402380: a(n) = 1 + Sum_{k=1..n} binomial(k+2,k) * a(n-k).

Offset 0, canonical program `A402380.P10968575607552383000`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402380 (n : ℕ) : ℤ :=
  A402380.P10968575607552383000.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402380.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402381.P17987411779444983411

`ogf((1-3x+3x^2-x^3)/(1-8x+12x^2-8x^3+2x^4))`
-/

namespace A402381.P17987411779444983411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3, -1] [1, -8, 12, -8, 2] n

end

end A402381.P17987411779444983411

noncomputable section

/-- A402381: a(n) = 1 + Sum_{k=1..n} binomial(k+3,k) * a(n-k).

Offset 0, canonical program `A402381.P17987411779444983411`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402381 (n : ℕ) : ℤ :=
  A402381.P17987411779444983411.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402381.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402382.P14542025862079204209

`ogf((1-4x+6x^2-4x^3+x^4)/(1-10x+20x^2-20x^3+10x^4-2x^5))`
-/

namespace A402382.P14542025862079204209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6, -4, 1] [1, -10, 20, -20, 10, -2] n

end

end A402382.P14542025862079204209

noncomputable section

/-- A402382: a(n) = 1 + Sum_{k=1..n} binomial(k+4,k) * a(n-k).

Offset 0, canonical program `A402382.P14542025862079204209`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402382 (n : ℕ) : ℤ :=
  A402382.P14542025862079204209.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402382.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402397.P1678479917354929505

`ogf((1-2x+x^2)/(1-4x+2x^2-x^3))`
-/

namespace A402397.P1678479917354929505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -4, 2, -1] n

end

end A402397.P1678479917354929505

noncomputable section

/-- A402397: a(n) = 1 + Sum_{k=1..n} k^2 * a(n-k).

Offset 0, canonical program `A402397.P1678479917354929505`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402397 (n : ℕ) : ℤ :=
  A402397.P1678479917354929505.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402397.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402398.P1342544052929108606

`ogf((1-3x+3x^2-x^3)/(1-5x+2x^2-5x^3+x^4))`
-/

namespace A402398.P1342544052929108606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 3, -1] [1, -5, 2, -5, 1] n

end

end A402398.P1342544052929108606

noncomputable section

/-- A402398: a(n) = 1 + Sum_{k=1..n} k^3 * a(n-k).

Offset 0, canonical program `A402398.P1342544052929108606`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402398 (n : ℕ) : ℤ :=
  A402398.P1342544052929108606.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402398.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402399.P879438839120521346

`ogf((1-4x+6x^2-4x^3+x^4)/(1-6x-x^2-21x^3+4x^4-x^5))`
-/

namespace A402399.P879438839120521346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, 6, -4, 1] [1, -6, -1, -21, 4, -1] n

end

end A402399.P879438839120521346

noncomputable section

/-- A402399: a(n) = 1 + Sum_{k=1..n} k^4 * a(n-k).

Offset 0, canonical program `A402399.P879438839120521346`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402399 (n : ℕ) : ℤ :=
  A402399.P879438839120521346.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402399.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402400.P4585264540923044159

`ogf((1-5x+10x^2-10x^3+5x^4-x^5)/(1-7x-11x^2-86x^3-11x^4-7x^5+x^6))`
-/

namespace A402400.P4585264540923044159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5, 10, -10, 5, -1] [1, -7, -11, -86, -11, -7, 1] n

end

end A402400.P4585264540923044159

noncomputable section

/-- A402400: a(n) = 1 + Sum_{k=1..n} k^5 * a(n-k).

Offset 0, canonical program `A402400.P4585264540923044159`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402400 (n : ℕ) : ℤ :=
  A402400.P4585264540923044159.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402400.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402401.P17400436899153780874

`ogf((1-6x+15x^2-20x^3+15x^4-6x^5+x^6)/(1-7x-11x^2-86x^3-11x^4-7x^5+x^6))`
-/

namespace A402401.P17400436899153780874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -6, 15, -20, 15, -6, 1] [1, -7, -11, -86, -11, -7, 1] n

end

end A402401.P17400436899153780874

noncomputable section

/-- A402401: a(0) = 1; a(n) = Sum_{k=1..n} k^5 * a(n-k).

Offset 0, canonical program `A402401.P17400436899153780874`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402401 (n : ℕ) : ℤ :=
  A402401.P17400436899153780874.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402401.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402521.P2935209957007020419

`ogf((1-3x+11x^2-3x^3+16x^4+2x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A402521.P2935209957007020419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 11, -3, 16, 2] [1, -5, 10, -10, 5, -1] n

end

end A402521.P2935209957007020419

noncomputable section

/-- A402521: Number of minimal hull sets in the n X n grid graph.

Offset 1, canonical program `A402521.P2935209957007020419`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402521 (n : ℕ) : ℤ :=
  A402521.P2935209957007020419.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402521.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402604.P8543458739852348000

`ogf((1+5x+15x^2+27x^3+31x^4+17x^5+3x^6)/(1-2x+x^2))`
-/

namespace A402604.P8543458739852348000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 15, 27, 31, 17, 3] [1, -2, 1] n

end

end A402604.P8543458739852348000

noncomputable section

/-- A402604: Number of distinct sums payable with exactly n Euro banknotes (5, 10, 20, 50, 100, 200, 500 Euros).

Offset 0, canonical program `A402604.P8543458739852348000`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402604 (n : ℕ) : ℤ :=
  A402604.P8543458739852348000.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402604.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402682.P14141162490307084383

`ogf((2x^5-2x^6)/(1-15x+80x^2-167x^3+62x^4+93x^5+116x^6-22x^7-40x^8))`
-/

namespace A402682.P14141162490307084383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 2, -2] [1, -15, 80, -167, 62, 93, 116, -22, -40] n

end

end A402682.P14141162490307084383

noncomputable section

/-- A402682: Number of positive integers m <= 5^n outside 1 + K_5 that create no 5-term arithmetic progression with m as first term and four terms in the tail {1+x: x >= 5^n, all base-5 digits of x in {0,1,2,3}}.

Offset 1, canonical program `A402682.P14141162490307084383`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402682 (n : ℕ) : ℤ :=
  A402682.P14141162490307084383.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A402682.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A402708.P11570567149483632241

`4*a(n-1)+3*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=1, a(2)=7`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402708.P11570567149483632241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 7] fun n a =>
  4 * a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3)

end

end A402708.P11570567149483632241

noncomputable section

/-- A402708: a(n) = 4*a(n-1) + 3*a(n-2) - 2*a(n-3) for n >= 3, starting with a(0) = 1, a(1) = 1, and a(2) = 7.

Offset 0, canonical program `A402708.P11570567149483632241`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)-2*a(n-3)` (program `A402708.P11570567149483632241`, by `A402708.P11570567149483632241.correct`). Lean does not check the parsing of the name. -/
def A402708 (n : ℕ) : ℤ :=
  A402708.P11570567149483632241.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)+3*a(n-2)-2*a(n-3)` (program `A402708.P11570567149483632241`, by `A402708.P11570567149483632241.correct`). Lean does not check the parsing of the name. -/
def A402708.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A402901.P7255083682316856908

`∑{#}[n, gcd(ceil((n+1)/(#+1)), n+1)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A402901.P7255083682316856908
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Int.gcd ⌈(n + 1 : ℚ) / (k + 1 : ℚ)⌉ (n + 1 : ℤ)

end

end A402901.P7255083682316856908

noncomputable section

/-- A402901: a(n) = Sum_{k=1..n} gcd(ceiling(n/k), n).

Offset 1, canonical program `A402901.P7255083682316856908`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd(ceil((n+1)/(#+1)), n+1)]` (program `A402901.P7255083682316856908`, by `A402901.P7255083682316856908.correct`). Lean does not check the parsing of the name. -/
def A402901 (n : ℕ) : ℤ :=
  (A402901.P7255083682316856908.a (n - 1) : ℤ)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, gcd(ceil((n+1)/(#+1)), n+1)]` (program `A402901.P7255083682316856908`, by `A402901.P7255083682316856908.correct`). Lean does not check the parsing of the name. -/
def A402901.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A402918.P1731715425981984753

`ogf((1+2x+8x^2+54x^3+34x^4+72x^5+41x^6+20x^7+16x^8)/(1-3x^3+3x^6-x^9))`
-/

namespace A402918.P1731715425981984753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 8, 54, 34, 72, 41, 20, 16] [1, 0, 0, -3, 0, 0, 3, 0, 0, -1] n

end

end A402918.P1731715425981984753

noncomputable section

/-- A402918: a(n) is the area enclosed by the spirolateral of order k with turn angle 90 degrees, where k is the n-th positive integer not divisible by 4.

Offset 1, canonical program `A402918.P1731715425981984753`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 436 terms. -/
def A402918 (n : ℕ) : ℤ :=
  A402918.P1731715425981984753.a (n - 1)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 436 terms. -/
def A402918.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A403018.P530363369311742576

`∑{digits}[n+1, #+9]-10`
-/

namespace A403018.P530363369311742576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + 9).sum : ℕ) : ℤ) - 10

end

end A403018.P530363369311742576

noncomputable section

/-- A403018: a(n) = max_{i=0..n} S_10(i) + S_10(n-i) where S_10(x) = A007953(x) is the decimal digit sum of x.

Offset 0, canonical program `A403018.P530363369311742576`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A403018 (n : ℕ) : ℤ :=
  A403018.P530363369311742576.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A403018.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A403065.P12412747933583483111

`C(col(n)+2, 2)+(row(n)-col(n))*C(col(n)+4, 4)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403065.P12412747933583483111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triCol n + 2) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) * (Nat.choose (SequenceMachineLib.triCol n + 4) 4 : ℤ)

end

end A403065.P12412747933583483111

noncomputable section

/-- A403065: Square array A(n,k) = binomial(n+1,2) + k*binomial(n+3,4), n >= 1, k >= 0, read by antidiagonals: A(n,k) is the sum of the internal entries in rows 2 through n+1 of the generalized Rascal triangle with entries 1 + k*m*(r-m).

Offset 1, canonical program `A403065.P12412747933583483111`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(col(n)+2, 2)+(row(n)-col(n))*C(col(n)+4, 4)` (program `A403065.P12412747933583483111`, by `A403065.P12412747933583483111.correct`). Lean does not check the parsing of the name. -/
def A403065 (n : ℕ) : ℤ :=
  A403065.P12412747933583483111.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(col(n)+2, 2)+(row(n)-col(n))*C(col(n)+4, 4)` (program `A403065.P12412747933583483111`, by `A403065.P12412747933583483111.correct`). Lean does not check the parsing of the name. -/
def A403065.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A403113.P13912785628232656635

`(2*(n+1))!-∑{#}[n+1, (-1)^#*C(n+1, #)*2^#*(2*(n+1)-#)!]`
-/

namespace A403113.P13912785628232656635
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (2 * (n + 1)) : ℤ) - ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * (Nat.choose (n + 1) k : ℤ) * (2 ^ k : ℤ) * (Nat.factorial ((2 * (n + 1) : ℤ) - (k : ℤ)).toNat : ℤ)

end

end A403113.P13912785628232656635

noncomputable section

/-- A403113: a(n) is the number of permutations (x_1,x_2,...,x_{2n}) of the set {1,2,...,2n}, n > 0 such that |x_i - x_{i+1}| = n for at least one i in {1,2,...,2n-1}. Such a sequence is said to have property P.

Offset 1, canonical program `A403113.P13912785628232656635`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403113 (n : ℕ) : ℤ :=
  A403113.P13912785628232656635.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403113.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403124.P8318252770470383854

`a(n-1)` with `a(0)=6, a(1)=6, a(2)=6, a(3)=8, a(4)=7, a(5)=7, a(6)=8`
-/

namespace A403124.P8318252770470383854
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6, 6, 6, 8, 7, 7, 8] fun n a =>
  a (n - 1)

end

end A403124.P8318252770470383854

noncomputable section

/-- A403124: Zero forcing number of the generalized Petersen graph P(n,3).

Offset 7, canonical program `A403124.P8318252770470383854`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A403124 (n : ℕ) : ℤ :=
  (A403124.P8318252770470383854.a (n - 7) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A403124.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A403125.P2951566526411331954

`1+floor(5*(a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3)))/12)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=3, a(6)=3, a(7)=4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403125.P2951566526411331954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 3, 3, 3, 4] fun n a =>
  1 + ⌊(5 * (a ((n : ℤ) - a (n - 1)).toNat + a ((n : ℤ) - a (n - 2)).toNat + a ((n : ℤ) - a (n - 3)).toNat) : ℚ) / 12⌋

end

end A403125.P2951566526411331954

noncomputable section

/-- A403125: a(1) = a(2) = a(3) = 1; for n >= 4, a(n) = 1 + floor(5*(a(n-a(n-1)) + a(n-a(n-2)) + a(n-a(n-3)))/12).

Offset 1, canonical program `A403125.P2951566526411331954`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+floor(5*(a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3)))/12)` (program `A403125.P2951566526411331954`, by `A403125.P2951566526411331954.correct`). Lean does not check the parsing of the name. -/
def A403125 (n : ℕ) : ℤ :=
  A403125.P2951566526411331954.a (n - 1)

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+floor(5*(a(n-a(n-1))+a(n-a(n-2))+a(n-a(n-3)))/12)` (program `A403125.P2951566526411331954`, by `A403125.P2951566526411331954.correct`). Lean does not check the parsing of the name. -/
def A403125.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A403214.P1761717578813396566

`(7*n²+17*n+7)*a(n-1)+2*n²*(2*n-1)²*a(n-2)` with `a(0)=7, a(1)=219`
-/

namespace A403214.P1761717578813396566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7, 219] fun n a =>
  (7 * n ^ 2 + 17 * n + 7 : ℤ) * a (n - 1) + (2 * n ^ 2 : ℤ) * ((2 * n : ℤ) - 1) ^ 2 * a (n - 2)

end

end A403214.P1761717578813396566

noncomputable section

/-- A403214: Numerators of the convergents of the generalized continued fraction 7 + 2/(31 + 72/(69 + ...)), with partial denominators 7*n^2 + 17*n + 7 and partial numerators 2*n^2*(2*n-1)^2, whose limit is 1/(Pi-3).

Offset 0, canonical program `A403214.P1761717578813396566`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403214 (n : ℕ) : ℤ :=
  A403214.P1761717578813396566.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403214.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403215.P2094655105352847926

`(7*n²+17*n+7)*a(n-1)+2*n²*(2*n-1)²*a(n-2)` with `a(0)=1, a(1)=31`
-/

namespace A403215.P2094655105352847926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 31] fun n a =>
  (7 * n ^ 2 + 17 * n + 7 : ℤ) * a (n - 1) + (2 * n ^ 2 : ℤ) * ((2 * n : ℤ) - 1) ^ 2 * a (n - 2)

end

end A403215.P2094655105352847926

noncomputable section

/-- A403215: Denominators of the convergents of the generalized continued fraction 7 + 2/(31 + 72/(69 + ...)), with partial denominators 7*n^2 + 17*n + 7 and partial numerators 2*n^2*(2*n-1)^2, whose limit is 1/(Pi-3).

Offset 0, canonical program `A403215.P2094655105352847926`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403215 (n : ℕ) : ℤ :=
  A403215.P2094655105352847926.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403215.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403291.P13183145180429182587

`ogf((1+2x+5x^2+5x^3+5x^4+5x^5+7x^6+3x^7+7x^8+5x^9+5x^10+5x^11+5x^12+2x^13+x^14)/(1-2x+x^2-x^12+2x^13-x^14))`
-/

namespace A403291.P13183145180429182587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 5, 5, 5, 5, 7, 3, 7, 5, 5, 5, 5, 2, 1] [1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 2, -1] n

end

end A403291.P13183145180429182587

noncomputable section

/-- A403291: Coordination sequence for the cubic-layer atoms of the 6H (ABCACB) stacking of diamond that are bonded to a hexagonal layer.

Offset 0, canonical program `A403291.P13183145180429182587`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 819 terms. -/
def A403291 (n : ℕ) : ℤ :=
  A403291.P13183145180429182587.a n

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 819 terms. -/
def A403291.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A403299.P15722611571346976716

`ogf((4x^2+10x^3+13x^4+6x^5+x^6)/(1-2x-2x^2+6x^3-6x^5+2x^6+2x^7-x^8))`
-/

namespace A403299.P15722611571346976716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 4, 10, 13, 6, 1] [1, -2, -2, 6, 0, -6, 2, 2, -1] n

end

end A403299.P15722611571346976716

noncomputable section

/-- A403299: Number of unordered pairs of distinct triples (a,b,c) in {0,...,n}^3 having equal sums a+b+c and equal differences c-a.

Offset 0, canonical program `A403299.P15722611571346976716`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403299 (n : ℕ) : ℤ :=
  A403299.P15722611571346976716.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403299.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403333.P14902491280000825208

`ogf((1+4x-x^2)/(1-8x+18x^2-8x^3+x^4))`
-/

namespace A403333.P14902491280000825208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, -1] [1, -8, 18, -8, 1] n

end

end A403333.P14902491280000825208

noncomputable section

/-- A403333: Sum over all spanning trees of the n-ladder graph P_n X K_2 of the total number of edges of the n tree paths joining the two ends of each rung.

Offset 1, canonical program `A403333.P14902491280000825208`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403333 (n : ℕ) : ℤ :=
  A403333.P14902491280000825208.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403333.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403414.P4683743530393247690

`C(n, 2)*2^(n*(n+1)/2)`
-/

namespace A403414.P4683743530393247690
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℝ) * (2 : ℝ) ^ ((n * (n + 1) : ℚ) / 2 : ℝ)

end

end A403414.P4683743530393247690

noncomputable section

/-- A403414: Number of binary relations on an n-element set at distance exactly 1 from the nearest symmetric relation, where distance is the number of ordered pairs in the symmetric difference.

Offset 0, canonical program `A403414.P4683743530393247690`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403414 (n : ℕ) : ℤ :=
  SequenceMachineLib.roundAway (A403414.P4683743530393247690.a n)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403414.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403481.P11102778170253497679

`(2^n-2)*(2^n-1)+1`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A403481.P11102778170253497679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - 2) * ((2 ^ n : ℤ) - 1) + 1

end

end A403481.P11102778170253497679

noncomputable section

/-- A403481: a(n) = (2^n - 2)*(2^n - 1) + 1.

Offset 0, canonical program `A403481.P11102778170253497679`. Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n-2)*(2^n-1)+1` (program `A403481.P11102778170253497679`, by `A403481.P11102778170253497679.correct`). Lean does not check the parsing of the name. -/
def A403481 (n : ℕ) : ℤ :=
  A403481.P11102778170253497679.a n

end

/-- Verified: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^n-2)*(2^n-1)+1` (program `A403481.P11102778170253497679`, by `A403481.P11102778170253497679.correct`). Lean does not check the parsing of the name. -/
def A403481.provenance : SequenceMachineLib.Provenance := .verified

/-! ## A403490.P7284292749621840977

`a(n-6)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2, a(4)=0, a(5)=0`
-/

namespace A403490.P7284292749621840977
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0, 2, 0, 0] fun n a =>
  a (n - 6)

end

end A403490.P7284292749621840977

noncomputable section

/-- A403490: Exponent of the highest power of 2 dividing the n-th Lucas number A000032(n).

Offset 0, canonical program `A403490.P7284292749621840977`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403490 (n : ℕ) : ℤ :=
  (A403490.P7284292749621840977.a n : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403490.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403492.P7412126089455428632

`val(lcm(2, n)+2, 3)`
-/

namespace A403492.P7412126089455428632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (Nat.lcm 2 n + 2) 3

end

end A403492.P7412126089455428632

noncomputable section

/-- A403492: Exponent of the highest power of 3 dividing A077939(n-1).

Offset 1, canonical program `A403492.P7412126089455428632`. Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A403492 (n : ℕ) : ℤ :=
  (A403492.P7412126089455428632.a (n - 1) : ℤ)

end

/-- Conjectured: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. -/
def A403492.provenance : SequenceMachineLib.Provenance := .conjectured

/-! ## A403613.P6677105121544938555

`ogf((1+26x+70x^2+26x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A403613.P6677105121544938555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 26, 70, 26, 1] [1, -5, 10, -10, 5, -1] n

end

end A403613.P6677105121544938555

noncomputable section

/-- A403613: a(n) is the sum of the cell labels of a hexagon with a side consisting of n cells in a zigzag numbering of a 120-degree sector of a hexagonal lattice.

Offset 1, canonical program `A403613.P6677105121544938555`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403613 (n : ℕ) : ℤ :=
  A403613.P6677105121544938555.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403613.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403626.P1189883173233363096

`gcd(val(n+1, 2), val(n+1, 3))`
-/

namespace A403626.P1189883173233363096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (SequenceMachineLib.valuation (n + 1) 2) (SequenceMachineLib.valuation (n + 1) 3)

end

end A403626.P1189883173233363096

noncomputable section

/-- A403626: Greatest common divisor of the exponents of the highest powers of 2 and 3 dividing k.

Offset 1, canonical program `A403626.P1189883173233363096`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403626 (n : ℕ) : ℤ :=
  (A403626.P1189883173233363096.a (n - 1) : ℤ)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403626.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403655.P3267198064596669485

`ogf((1+4x+6x^2)/(1-3x^2+2x^4))`
-/

namespace A403655.P3267198064596669485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 6] [1, 0, -3, 0, 2] n

end

end A403655.P3267198064596669485

noncomputable section

/-- A403655: Number of terms in the algebraic normal form over GF(2) of the center cell of elementary cellular automaton Rule 27 after n steps, starting from independent cells.

Offset 0, canonical program `A403655.P3267198064596669485`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403655 (n : ℕ) : ℤ :=
  A403655.P3267198064596669485.a n

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403655.provenance : SequenceMachineLib.Provenance := .assumedProven

/-! ## A403727.P8602057365631195391

`ogf((2-6x^2+4x^3+6x^5-8x^7)/(1-2x+2x^3-x^4-x^6+x^8))`
-/

namespace A403727.P8602057365631195391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 0, -6, 4, 0, 6, 0, -8] [1, -2, 0, 2, -1, 0, -1, 0, 1] n

end

end A403727.P8602057365631195391

noncomputable section

/-- A403727: Number of fixed points of the radius-2 majority cellular automaton on a ring of n cells.

Offset 1, canonical program `A403727.P8602057365631195391`. OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403727 (n : ℕ) : ℤ :=
  A403727.P8602057365631195391.a (n - 1)

end

/-- OEIS-proven: the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. -/
def A403727.provenance : SequenceMachineLib.Provenance := .assumedProven

