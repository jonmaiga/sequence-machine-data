import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C007
import Seq.B000.C008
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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A392400: a(n) = Sum_{k=0..floor(n/2)} binomial(2*n-k,3*k).

The programs for A392400, the canonical program `A392400.P16542195087535919003` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392400 has offset 0).

The definition of A392400 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(2*n-#, 3*#)]` (program `A392400.P16542195087535919003`, by `A392400.P16542195087535919003.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392400.P2331487189725770672

`ogf((1-2x-x^3)/(1-3x+x^2-7x^3+x^4))`
-/

namespace A392400.P2331487189725770672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 0, -1] [1, -3, 1, -7, 1] n

end

end A392400.P2331487189725770672

namespace A392400

/-- `ogf((1-2x-x^3)/(1-3x+x^2-7x^3+x^4))` -/
def P2331487189725770672.Spec : Prop :=
  ∀ n, P2331487189725770672.a n = A392400 n

end A392400

/-! ## A392400.P9822403989897879702

`3*a(n-1)-a(n-2)+7*a(n-3)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=11`
-/

namespace A392400.P9822403989897879702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 11] fun n a =>
  3 * a (n - 1) - a (n - 2) + 7 * a (n - 3) - a (n - 4)

end

end A392400.P9822403989897879702

namespace A392400

/-- `3*a(n-1)-a(n-2)+7*a(n-3)-a(n-4)` -/
def P9822403989897879702.Spec : Prop :=
  ∀ n, P9822403989897879702.a n = A392400 n

end A392400

/-! ## A392400.P16542195087535919003

`∑{#}[floor(n/2), C(2*n-#, 3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392400

/-- `∑{#}[floor(n/2), C(2*n-#, 3*#)]` -/
def P16542195087535919003.Spec : Prop :=
  ∀ n, (P16542195087535919003.a n : ℤ) = A392400 n

theorem P16542195087535919003.correct : P16542195087535919003.Spec := by
  intro n
  simp only [A392400]

end A392400

/-! ## A392400.P2451044354759096935

`A003522(2*n)`
-/

namespace A392400.P2451044354759096935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003522 (2 * n)

end

end A392400.P2451044354759096935

namespace A392400

/-- `A003522(2*n)` -/
def P2451044354759096935.Spec : Prop :=
  ∀ n, P2451044354759096935.a n = A392400 n

end A392400

/-! ## A392400.P11361281443908127905

`A017817(6*n)`
-/

namespace A392400.P11361281443908127905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017817 (6 * n)

end

end A392400.P11361281443908127905

namespace A392400

/-- `A017817(6*n)` -/
def P11361281443908127905.Spec : Prop :=
  ∀ n, P11361281443908127905.a n = A392400 n

end A392400

/-! ## A392400.P6662926262614108673

`A127838(A016969(n))`
-/

namespace A392400.P6662926262614108673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127838 (A016969 n).toNat

end

end A392400.P6662926262614108673

namespace A392400

/-- `A127838(A016969(n))` -/
def P6662926262614108673.Spec : Prop :=
  ∀ n, P6662926262614108673.a n = A392400 n

end A392400

/-! ## A392400.P9756695087174553688

`A062200(A033627(n+1))`
-/

namespace A392400.P9756695087174553688
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062200 (A033627 (n + 1)).toNat

end

end A392400.P9756695087174553688

namespace A392400

/-- `A062200(A033627(n+1))` -/
def P9756695087174553688.Spec : Prop :=
  ∀ n, P9756695087174553688.a n = A392400 n

end A392400

/-!
# A392401: a(n) = Sum_{k=0..floor(2*n/5)} binomial(2*n-2*k,3*k).

The programs for A392401, the canonical program `A392401.P2593509763252056948` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392401 has offset 0).

The definition of A392401 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*n-2*#, 3*#)]` (program `A392401.P2593509763252056948`, by `A392401.P2593509763252056948.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392401.P16324659011059675246

`ogf((1-2x+x^2-2x^3)/(1-3x+3x^2-7x^3-2x^4-x^5))`
-/

namespace A392401.P16324659011059675246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, -2] [1, -3, 3, -7, -2, -1] n

end

end A392401.P16324659011059675246

namespace A392401

/-- `ogf((1-2x+x^2-2x^3)/(1-3x+3x^2-7x^3-2x^4-x^5))` -/
def P16324659011059675246.Spec : Prop :=
  ∀ n, P16324659011059675246.a n = A392401 n

end A392401

/-! ## A392401.P664316746938785616

`3*a(n-1)-3*a(n-2)+7*a(n-3)+2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=5, a(4)=21`
-/

namespace A392401.P664316746938785616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 5, 21] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + 7 * a (n - 3) + 2 * a (n - 4) + a (n - 5)

end

end A392401.P664316746938785616

namespace A392401

/-- `3*a(n-1)-3*a(n-2)+7*a(n-3)+2*a(n-4)+a(n-5)` -/
def P664316746938785616.Spec : Prop :=
  ∀ n, P664316746938785616.a n = A392401 n

end A392401

/-! ## A392401.P2593509763252056948

`∑{#}[floor(2*n/5), C(2*n-2*#, 3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392401

/-- `∑{#}[floor(2*n/5), C(2*n-2*#, 3*#)]` -/
def P2593509763252056948.Spec : Prop :=
  ∀ n, (P2593509763252056948.a n : ℤ) = A392401 n

theorem P2593509763252056948.correct : P2593509763252056948.Spec := by
  intro n
  simp only [A392401]

end A392401

/-! ## A392401.P12886970555162337581

`A137356(2*n)`
-/

namespace A392401.P12886970555162337581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137356 (2 * n)

end

end A392401.P12886970555162337581

namespace A392401

/-- `A137356(2*n)` -/
def P12886970555162337581.Spec : Prop :=
  ∀ n, P12886970555162337581.a n = A392401 n

end A392401

/-! ## A392401.P16739394732797870385

`A052920(6*n)`
-/

namespace A392401.P16739394732797870385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (6 * n)

end

end A392401.P16739394732797870385

namespace A392401

/-- `A052920(6*n)` -/
def P16739394732797870385.Spec : Prop :=
  ∀ n, P16739394732797870385.a n = A392401 n

end A392401

/-! ## A392401.P11853582378775695500

`A137357(2*n+1)-A137357(2*n)`
-/

namespace A392401.P11853582378775695500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137357 (2 * n + 1) - A137357 (2 * n)

end

end A392401.P11853582378775695500

namespace A392401

/-- `A137357(2*n+1)-A137357(2*n)` -/
def P11853582378775695500.Spec : Prop :=
  ∀ n, P11853582378775695500.a n = A392401 n

end A392401

/-!
# A392402: a(n) = Sum_{k=0..floor(n/3)} binomial(2*n-3*k,3*k).

The programs for A392402, the canonical program `A392402.P4148536278628043714` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392402 has offset 0).

The definition of A392402 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(2*n-3*#, 3*#)]` (program `A392402.P4148536278628043714`, by `A392402.P4148536278628043714.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392402.P17744069880731391060

`ogf((1-2x+x^2-x^3-x^4)/(1-3x+3x^2-3x^3-6x^4+x^6))`
-/

namespace A392402.P17744069880731391060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, -1, -1] [1, -3, 3, -3, -6, 0, 1] n

end

end A392402.P17744069880731391060

namespace A392402

/-- `ogf((1-2x+x^2-x^3-x^4)/(1-3x+3x^2-3x^3-6x^4+x^6))` -/
def P17744069880731391060.Spec : Prop :=
  ∀ n, P17744069880731391060.a n = A392402 n

end A392402

/-! ## A392402.P10531053733747042139

`3*a(n-1)-3*a(n-2)+3*a(n-3)+6*a(n-4)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=11, a(5)=36`
-/

namespace A392402.P10531053733747042139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2, 11, 36] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + 3 * a (n - 3) + 6 * a (n - 4) - a (n - 6)

end

end A392402.P10531053733747042139

namespace A392402

/-- `3*a(n-1)-3*a(n-2)+3*a(n-3)+6*a(n-4)-a(n-6)` -/
def P10531053733747042139.Spec : Prop :=
  ∀ n, P10531053733747042139.a n = A392402 n

end A392402

/-! ## A392402.P4148536278628043714

`∑{#}[floor(n/3), C(2*n-3*#, 3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392402

/-- `∑{#}[floor(n/3), C(2*n-3*#, 3*#)]` -/
def P4148536278628043714.Spec : Prop :=
  ∀ n, (P4148536278628043714.a n : ℤ) = A392402 n

theorem P4148536278628043714.correct : P4148536278628043714.Spec := by
  intro n
  simp only [A392402]

end A392402

/-! ## A392402.P7232094517879422925

`A100134(2*n)`
-/

namespace A392402.P7232094517879422925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100134 (2 * n)

end

end A392402.P7232094517879422925

namespace A392402

/-- `A100134(2*n)` -/
def P7232094517879422925.Spec : Prop :=
  ∀ n, P7232094517879422925.a n = A392402 n

end A392402

/-! ## A392402.P15376135324642797808

`A102516(2*n+1)-A102516(2*n)`
-/

namespace A392402.P15376135324642797808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102516 (2 * n + 1) - A102516 (2 * n)

end

end A392402.P15376135324642797808

namespace A392402

/-- `A102516(2*n+1)-A102516(2*n)` -/
def P15376135324642797808.Spec : Prop :=
  ∀ n, P15376135324642797808.a n = A392402 n

end A392402

/-!
# A392403: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*n-4*k,3*k).

The programs for A392403, the canonical program `A392403.P12034169786468270815` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392403 has offset 0).

The definition of A392403 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*n-4*#, 3*#)]` (program `A392403.P12034169786468270815`, by `A392403.P12034169786468270815.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392403.P10665682597786650386

`ogf((1-2x+x^2-2x^4)/(1-3x+3x^2-x^3-6x^4-2x^5-x^7))`
-/

namespace A392403.P10665682597786650386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, 0, -2] [1, -3, 3, -1, -6, -2, 0, -1] n

end

end A392403.P10665682597786650386

namespace A392403

/-- `ogf((1-2x+x^2-2x^4)/(1-3x+3x^2-x^3-6x^4-2x^5-x^7))` -/
def P10665682597786650386.Spec : Prop :=
  ∀ n, P10665682597786650386.a n = A392403 n

end A392403

/-! ## A392403.P12034169786468270815

`∑{#}[floor(2*n/7), C(2*n-4*#, 3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392403

/-- `∑{#}[floor(2*n/7), C(2*n-4*#, 3*#)]` -/
def P12034169786468270815.Spec : Prop :=
  ∀ n, (P12034169786468270815.a n : ℤ) = A392403 n

theorem P12034169786468270815.correct : P12034169786468270815.Spec := by
  intro n
  simp only [A392403]

end A392403

/-! ## A392403.P11128076169223223160

`A370722(2*n)`
-/

namespace A392403.P11128076169223223160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370722 (2 * n)

end

end A392403.P11128076169223223160

namespace A392403

/-- `A370722(2*n)` -/
def P11128076169223223160.Spec : Prop :=
  ∀ n, P11128076169223223160.a n = A392403 n

/-- Found by the tactic `unfold_references`. -/
theorem P11128076169223223160.correct : P11128076169223223160.Spec := by
  intro n
  simp only [A392403, Nat.add_sub_cancel, A392403.P11128076169223223160.a, A392403.P12034169786468270815.f1, A392403.P12034169786468270815.a, A370722, A370722.P12158226723633944557.f1, A370722.P12158226723633944557.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A392403

/-! ## A392403.P4681532190418179251

`A369814(6*n)`
-/

namespace A392403.P4681532190418179251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369814 (6 * n)

end

end A392403.P4681532190418179251

namespace A392403

/-- `A369814(6*n)` -/
def P4681532190418179251.Spec : Prop :=
  ∀ n, P4681532190418179251.a n = A392403 n

end A392403

/-!
# A392404: a(n) = Sum_{k=0..floor(n/4)} binomial(2*n-5*k,3*k).

The programs for A392404, the canonical program `A392404.P4945171953850268135` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392404 has offset 0).

The definition of A392404 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(2*n-5*#, 3*#)]` (program `A392404.P4945171953850268135`, by `A392404.P4945171953850268135.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392404.P11858337001114577281

`ogf((1-2x+x^2-x^4-x^5)/(1-3x+3x^2-x^3-2x^4-6x^5+x^8))`
-/

namespace A392404.P11858337001114577281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, 0, -1, -1] [1, -3, 3, -1, -2, -6, 0, 0, 1] n

end

end A392404.P11858337001114577281

namespace A392404

/-- `ogf((1-2x+x^2-x^4-x^5)/(1-3x+3x^2-x^3-2x^4-6x^5+x^8))` -/
def P11858337001114577281.Spec : Prop :=
  ∀ n, P11858337001114577281.a n = A392404 n

end A392404

/-! ## A392404.P4945171953850268135

`∑{#}[floor(n/4), C(2*n-5*#, 3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392404

/-- `∑{#}[floor(n/4), C(2*n-5*#, 3*#)]` -/
def P4945171953850268135.Spec : Prop :=
  ∀ n, (P4945171953850268135.a n : ℤ) = A392404 n

theorem P4945171953850268135.correct : P4945171953850268135.Spec := by
  intro n
  simp only [A392404]

end A392404

/-! ## A392404.P10344927476972849789

`A113032(2*n)`
-/

namespace A392404.P10344927476972849789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113032 (2 * n)

end

end A392404.P10344927476972849789

namespace A392404

/-- `A113032(2*n)` -/
def P10344927476972849789.Spec : Prop :=
  ∀ n, P10344927476972849789.a n = A392404 n

/-- Found by the tactic `unfold_references`. -/
theorem P10344927476972849789.correct : P10344927476972849789.Spec := by
  intro n
  simp only [A392404, Nat.add_sub_cancel, A392404.P10344927476972849789.a, A392404.P4945171953850268135.f1, A392404.P4945171953850268135.a, A113032, A113032.P10637842721676524923.f1, A113032.P10637842721676524923.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A392404

/-! ## A392404.P10805891359671810527

`A376786(n)-A056239(A003946(n))`
-/

namespace A392404.P10805891359671810527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376786 n - A056239 (A003946 n).toNat

end

end A392404.P10805891359671810527

namespace A392404

/-- `A376786(n)-A056239(A003946(n))` -/
def P10805891359671810527.Spec : Prop :=
  ∀ n, P10805891359671810527.a n = A392404 n

end A392404

/-!
# A392405: a(n) = Sum_{k=0..floor(2*n/9)} binomial(2*n-6*k,3*k).

The programs for A392405, the canonical program `A392405.P3487957200646375929` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392405 has offset 0).

The definition of A392405 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/9), C(2*n-6*#, 3*#)]` (program `A392405.P3487957200646375929`, by `A392405.P3487957200646375929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392405.P6696648801959489503

`ogf((1-2x+x^2-2x^5)/(1-3x+3x^2-x^3-6x^5-2x^6-x^9))`
-/

namespace A392405.P6696648801959489503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1, 0, 0, -2] [1, -3, 3, -1, 0, -6, -2, 0, 0, -1] n

end

end A392405.P6696648801959489503

namespace A392405

/-- `ogf((1-2x+x^2-2x^5)/(1-3x+3x^2-x^3-6x^5-2x^6-x^9))` -/
def P6696648801959489503.Spec : Prop :=
  ∀ n, P6696648801959489503.a n = A392405 n

end A392405

/-! ## A392405.P3487957200646375929

`∑{#}[floor(2*n/9), C(2*n-6*#, 3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392405

/-- `∑{#}[floor(2*n/9), C(2*n-6*#, 3*#)]` -/
def P3487957200646375929.Spec : Prop :=
  ∀ n, (P3487957200646375929.a n : ℤ) = A392405 n

theorem P3487957200646375929.correct : P3487957200646375929.Spec := by
  intro n
  simp only [A392405]

end A392405

/-! ## A392405.P6051918854902589064

`A100792(A392399(n))`
-/

namespace A392405.P6051918854902589064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100792 (A392399 n).toNat

end

end A392405.P6051918854902589064

namespace A392405

/-- `A100792(A392399(n))` -/
def P6051918854902589064.Spec : Prop :=
  ∀ n, P6051918854902589064.a n = A392405 n

end A392405

/-! ## A392405.P86515130914465243

`A325131(A100136(n+1))`
-/

namespace A392405.P86515130914465243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325131 (A100136 (n + 1)).toNat

end

end A392405.P86515130914465243

namespace A392405

/-- `A325131(A100136(n+1))` -/
def P86515130914465243.Spec : Prop :=
  ∀ n, P86515130914465243.a n = A392405 n

end A392405

/-!
# A392407: Indices in Recamán's sequence A005132 which are the result of a record number of subtraction steps.

The programs for A392407, there is no canonical definition to state claims against.
-/

/-! ## A392407.P3138147671200750209

`A108840(1+n)+n`
-/

namespace A392407.P3138147671200750209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108840 (1 + n) + (n : ℤ)

end

end A392407.P3138147671200750209

/-!
# A392408: Number of permutations p of [n] such that i + p(i) is composite for all i.

The programs for A392408, there is no canonical definition to state claims against.
-/

/-! ## A392408.P2164434534396190783

`A127684(A068514(n+2))`
-/

namespace A392408.P2164434534396190783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127684 (A068514 (n + 2)).toNat

end

end A392408.P2164434534396190783

/-!
# A392410: Number of full alternating sign matrices of size n.

The programs for A392410, there is no canonical definition to state claims against.
-/

/-! ## A392410.P8465061700899009230

`A347662(A175879(n+1))`
-/

namespace A392410.P8465061700899009230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347662 (A175879 (n + 1)).toNat

end

end A392410.P8465061700899009230

/-! ## A392410.P525878639754700810

`A189635(A385304(n))+1`
-/

namespace A392410.P525878639754700810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189635 (A385304 n).toNat + 1

end

end A392410.P525878639754700810

/-!
# A392413: Array read by antidiagonals: T(m,n) is the number of partitions of the vertices of the grid graph P_m X P_n into total dominating sets.

The programs for A392413, there is no canonical definition to state claims against.
-/

/-! ## A392413.P3725409752086021262

`(A203285(n+1)/2+1)%A218354(n+1)`
-/

namespace A392413.P3725409752086021262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A203285 (n + 1) : ℚ) / 2 + 1)) (A218354 (n + 1))

end

end A392413.P3725409752086021262

/-! ## A392413.P4453909886250277621

`A008619(A203285(n+1))%A372024(n)`
-/

namespace A392413.P4453909886250277621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A008619 (A203285 (n + 1)).toNat) (A372024 n)

end

end A392413.P4453909886250277621

/-! ## A392413.P15050800142900883457

`A052938(A203285(n+1))*A134824(n)*A134824(n)`
-/

namespace A392413.P15050800142900883457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (A203285 (n + 1)).toNat * A134824 n * A134824 n

end

end A392413.P15050800142900883457

/-! ## A392413.P3381438961828135272

`A379002(A008459(n))%A086070(3*n+1)`
-/

namespace A392413.P3381438961828135272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A379002 (A008459 n).toNat) (A086070 (3 * n + 1))

end

end A392413.P3381438961828135272

/-!
# A392414: Number of partitions of the vertices of the n X n grid graph into total dominating sets.

The programs for A392414, there is no canonical definition to state claims against.
-/

/-! ## A392414.P7816318975731560600

`A392413((n+1)²+n²)`
-/

namespace A392414.P7816318975731560600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392413 ((n + 1) ^ 2 + n ^ 2)

end

end A392414.P7816318975731560600

/-! ## A392414.P11033701656566859752

`(A203279(n+1)/2+1)%A391825(n+1)`
-/

namespace A392414.P11033701656566859752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway ((A203279 (n + 1) : ℚ) / 2 + 1)) (A391825 (n + 1))

end

end A392414.P11033701656566859752

/-!
# A392415: Number of partitions of the vertices of the n-ladder graph into total dominating sets.

The programs for A392415, the canonical program `A392415.P712935102460050653` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392415 has offset 1).

The definition of A392415 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392415.P3385473320325253813

`ogf((1-6x^2+3x^3)/(1-3x+3x^3-x^4))`
-/

namespace A392415.P3385473320325253813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -6, 3] [1, -3, 0, 3, -1] n

end

end A392415.P3385473320325253813

namespace A392415

/-- `ogf((1-6x^2+3x^3)/(1-3x+3x^3-x^4))` -/
def P3385473320325253813.Spec : Prop :=
  ∀ n, P3385473320325253813.a n = A392415 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3385473320325253813.correct : P3385473320325253813.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392415, Nat.add_sub_cancel, A392415.P3385473320325253813.a, A392415.P712935102460050653.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392415

/-! ## A392415.P712935102460050653

`3*a(n-1)-3*a(n-3)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=3, a(3)=9`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392415

/-- `3*a(n-1)-3*a(n-3)+a(n-4)` -/
def P712935102460050653.Spec : Prop :=
  ∀ n, P712935102460050653.a n = A392415 (n + 1)

theorem P712935102460050653.correct : P712935102460050653.Spec := by
  intro n
  simp only [A392415, Nat.add_sub_cancel]

end A392415

/-! ## A392415.P16449491124463558345

`2*A007598(n)+1`
-/

namespace A392415.P16449491124463558345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007598 n + 1

end

end A392415.P16449491124463558345

namespace A392415

/-- `2*A007598(n)+1` -/
def P16449491124463558345.Spec : Prop :=
  ∀ n, P16449491124463558345.a n = A392415 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16449491124463558345.correct : P16449491124463558345.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392415] [A392415.P16449491124463558345.a, A392415.P712935102460050653.a] [A007598, A007598.P12226372241189459830.a, A000045, A000045.P11838749114346432762.a]

end A392415

/-! ## A392415.P10514158530978603160

`2*A000045(n)²+1`
-/

namespace A392415.P10514158530978603160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000045 n ^ 2 + 1

end

end A392415.P10514158530978603160

namespace A392415

/-- `2*A000045(n)²+1` -/
def P10514158530978603160.Spec : Prop :=
  ∀ n, P10514158530978603160.a n = A392415 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10514158530978603160.correct : P10514158530978603160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A392415] [A392415.P10514158530978603160.a, A392415.P712935102460050653.a] [A000045, A000045.P11838749114346432762.a]

end A392415

/-! ## A392415.P2928152172033990377

`2*round(ϕ^n/sqrt(5))²+1`
-/

namespace A392415.P2928152172033990377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.roundAway (Real.goldenRatio ^ n / Real.sqrt (5 : ℝ)) ^ 2 + 1

end

end A392415.P2928152172033990377

namespace A392415

/-- `2*round(ϕ^n/sqrt(5))²+1` -/
def P2928152172033990377.Spec : Prop :=
  ∀ n, P2928152172033990377.a n = A392415 (n + 1)

end A392415

/-!
# A392416: Number of partitions of the vertices of the n X 3 grid graph into total dominating sets.

The programs for A392416, the canonical program `A392416.P5032385543742993191` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392416 has offset 1).

The definition of A392416 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392416.P5032385543742993191

`ogf((1-3x+2x^2-29x^3+91x^4-120x^5+46x^6+20x^7-44x^8+24x^9)/(1-6x+5x^2+13x^3-12x^4-45x^5+70x^6-26x^7-12x^8+20x^9-8x^10))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392416

/-- `ogf((1-3x+2x^2-29x^3+91x^4-120x^5+46x^6+20x^7-44x^8+24x^9)/(1-6x+5x^2+13x^3-12x^4-45x^5+70x^6-26x^7-12x^8+20x^9-8x^10))` -/
def P5032385543742993191.Spec : Prop :=
  ∀ n, P5032385543742993191.a n = A392416 (n + 1)

theorem P5032385543742993191.correct : P5032385543742993191.Spec := by
  intro n
  simp only [A392416, Nat.add_sub_cancel]

end A392416

/-! ## A392416.P12317177431263186139

`A203280(n+1)/2+1`
-/

namespace A392416.P12317177431263186139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A203280 (n + 1) : ℚ) / 2 + 1

end

end A392416.P12317177431263186139

namespace A392416

/-- `A203280(n+1)/2+1` -/
def P12317177431263186139.Spec : Prop :=
  ∀ n, P12317177431263186139.a n = (A392416 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12317177431263186139.correct : P12317177431263186139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392416, Nat.add_sub_cancel, A392416.P12317177431263186139.a, A392416.P5032385543742993191.a, A203280, A203280.P12087381459521655576.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -3, 2, -29, 91, -120, 46, 20, -44, 24] [1, -6, 5, 13, -12, -45, 70, -26, -12, 20, -8] [1] [1, -6, 5, 13, -12, -45, 70, -26, -12, 20, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [0, 4, 8, -76, 104, -48, -8, 32, -32] [1, -5, 0, 13, 1, -44, 26, 0, -12, 8] [1, -1] [1, -6, 5, 13, -12, -45, 70, -26, -12, 20, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A392416

/-! ## A392416.P11064401140326926004

`A392413(A167614(n+1))`
-/

namespace A392416.P11064401140326926004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392413 (A167614 (n + 1)).toNat

end

end A392416.P11064401140326926004

namespace A392416

/-- `A392413(A167614(n+1))` -/
def P11064401140326926004.Spec : Prop :=
  ∀ n, P11064401140326926004.a n = A392416 (n + 1)

end A392416

/-! ## A392416.P17972647443059740226

`A328399(A203280(n+1))`
-/

namespace A392416.P17972647443059740226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (A203280 (n + 1)).toNat

end

end A392416.P17972647443059740226

namespace A392416

/-- `A328399(A203280(n+1))` -/
def P17972647443059740226.Spec : Prop :=
  ∀ n, P17972647443059740226.a n = A392416 (n + 1)

end A392416

/-!
# A392417: Array read by antidiagonals: T(m,n) is the number of mutual-visibility sets in the grid graph P_m X P_n.

The programs for A392417, there is no canonical definition to state claims against.
-/

/-! ## A392417.P17076523270287160984

`A345112(A000032(n))+A287151(n+1)`
-/

namespace A392417.P17076523270287160984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345112 (A000032 n).toNat + A287151 (n + 1)

end

end A392417.P17076523270287160984

/-! ## A392417.P13600715764310630582

`A231829(n+1)+A000002(A161479(n+1))`
-/

namespace A392417.P13600715764310630582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (n + 1) + A000002 (A161479 (n + 1)).toNat

end

end A392417.P13600715764310630582

/-! ## A392417.P6964194698541715530

`A305936(A048216(n+1))+A231829(n+1)`
-/

namespace A392417.P6964194698541715530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305936 (A048216 (n + 1)).toNat + A231829 (n + 1)

end

end A392417.P6964194698541715530

/-! ## A392417.P6515371309185851508

`A326753(A095263(n+3))+A287151(n+1)`
-/

namespace A392417.P6515371309185851508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326753 (A095263 (n + 3)).toNat + A287151 (n + 1)

end

end A392417.P6515371309185851508

/-! ## A392417.P16049718670509131886

`A231829(n+1)+A036580(A372816(3*n+1))`
-/

namespace A392417.P16049718670509131886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231829 (n + 1) + A036580 (A372816 (3 * n + 1)).toNat

end

end A392417.P16049718670509131886

/-!
# A392418: Number of mutual-visibility sets in the n X n grid graph.

The programs for A392418, there is no canonical definition to state claims against.
-/

/-! ## A392418.P14298551480620118916

`A392417((1+n)²+n²)`
-/

namespace A392418.P14298551480620118916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392417 ((1 + n) ^ 2 + n ^ 2)

end

end A392418.P14298551480620118916

/-!
# A392419: Number of mutual-visibility sets in the n X 3 grid graph.

The programs for A392419, the canonical program `A392419.P17131793529135666337` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392419 has offset 1).

The definition of A392419 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392419.P17131793529135666337

`ogf((7-8x+50x^2-36x^3+60x^4-36x^5+4x^6+4x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392419

/-- `ogf((7-8x+50x^2-36x^3+60x^4-36x^5+4x^6+4x^7-x^8)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P17131793529135666337.Spec : Prop :=
  ∀ n, P17131793529135666337.a n = A392419 (n + 1)

theorem P17131793529135666337.correct : P17131793529135666337.Spec := by
  intro n
  simp only [A392419, Nat.add_sub_cancel]

end A392419

/-! ## A392419.P12003489818639774897

`A392417(∑[2+n]+4)`
-/

namespace A392419.P12003489818639774897
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392417 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A392419.P12003489818639774897

namespace A392419

/-- `A392417(∑[2+n]+4)` -/
def P12003489818639774897.Spec : Prop :=
  ∀ n, P12003489818639774897.a n = A392419 (n + 1)

end A392419

/-!
# A392420: Number of mutual-visibility sets in the n X 4 grid graph.

The programs for A392420, the canonical program `A392420.P11806029563261720009` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392420 has offset 1).

The definition of A392420 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392420.P11806029563261720009

`ogf((11-5x+228x^2+129x^3+683x^4+128x^5-350x^6-99x^7+290x^8-141x^9+22x^10)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392420

/-- `ogf((11-5x+228x^2+129x^3+683x^4+128x^5-350x^6-99x^7+290x^8-141x^9+22x^10)/(1-9x+36x^2-84x^3+126x^4-126x^5+84x^6-36x^7+9x^8-x^9))` -/
def P11806029563261720009.Spec : Prop :=
  ∀ n, P11806029563261720009.a n = A392420 (n + 1)

theorem P11806029563261720009.correct : P11806029563261720009.Spec := by
  intro n
  simp only [A392420, Nat.add_sub_cancel]

end A392420

/-! ## A392420.P4165802598943527559

`A392417(C(n+3, 2)+n+7)`
-/

namespace A392420.P4165802598943527559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392417 (Nat.choose (n + 3) 2 + (n + 7))

end

end A392420.P4165802598943527559

namespace A392420

/-- `A392417(C(n+3, 2)+n+7)` -/
def P4165802598943527559.Spec : Prop :=
  ∀ n, P4165802598943527559.a n = A392420 (n + 1)

end A392420

/-!
# A392421: Number of mutual-visibility sets of size 3 in the n-cycle graph.

The programs for A392421, the canonical program `A392421.P13628368402688059629` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392421 has offset 1).

The definition of A392421 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392421.P11324314970227096263

`ogf((x^2+3x^3-2x^4)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`
-/

namespace A392421.P11324314970227096263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 3, -2] [1, -1, -3, 3, 3, -3, -1, 1] n

end

end A392421.P11324314970227096263

namespace A392421

/-- `ogf((x^2+3x^3-2x^4)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P11324314970227096263.Spec : Prop :=
  ∀ n, P11324314970227096263.a n = A392421 (n + 1)

end A392421

/-! ## A392421.P13628368402688059629

`C(n+1, 3)-(n+1)*C(floor(n/2), 2)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392421

/-- `C(n+1, 3)-(n+1)*C(floor(n/2), 2)` -/
def P13628368402688059629.Spec : Prop :=
  ∀ n, P13628368402688059629.a n = A392421 (n + 1)

theorem P13628368402688059629.correct : P13628368402688059629.Spec := by
  intro n
  simp only [A392421, Nat.add_sub_cancel]

end A392421

/-! ## A392421.P409989901421024333

`(n+1)*(2*(n+1)²+6*(n+1)-17+3*(-1)^(n+1)*(2*(n+1)-5))/48`
-/

namespace A392421.P409989901421024333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((2 * (n + 1) ^ 2 + 6 * (n + 1) : ℤ) - 17 + 3 * (-1) ^ (n + 1) * ((2 * (n + 1) : ℤ) - 5)) : ℚ) / 48

end

end A392421.P409989901421024333

namespace A392421

/-- `(n+1)*(2*(n+1)²+6*(n+1)-17+3*(-1)^(n+1)*(2*(n+1)-5))/48` -/
def P409989901421024333.Spec : Prop :=
  ∀ n, P409989901421024333.a n = (A392421 (n + 1) : ℚ)

end A392421

/-! ## A392421.P13268516470986910316

`A389177(n+1)-1-(n+1)-C(n+1, 2)`
-/

namespace A392421.P13268516470986910316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389177 (n + 1) - 1 - (n + 1 : ℤ) - (Nat.choose (n + 1) 2 : ℤ)

end

end A392421.P13268516470986910316

namespace A392421

/-- `A389177(n+1)-1-(n+1)-C(n+1, 2)` -/
def P13268516470986910316.Spec : Prop :=
  ∀ n, P13268516470986910316.a n = A392421 (n + 1)

end A392421

/-! ## A392421.P17507924577849544413

`(n+1)/3*A069981(n+1)`
-/

namespace A392421.P17507924577849544413
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 3 * (A069981 (n + 1) : ℚ)

end

end A392421.P17507924577849544413

namespace A392421

/-- `(n+1)/3*A069981(n+1)` -/
def P17507924577849544413.Spec : Prop :=
  ∀ n, P17507924577849544413.a n = (A392421 (n + 1) : ℚ)

end A392421

/-! ## A392421.P2273402700383865749

`∑{#}[n, C(#, 2)-C(floor(n/2), 2)]`
-/

namespace A392421.P2273402700383865749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((Nat.choose k 2 : ℤ) - (Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2 : ℤ))

end

end A392421.P2273402700383865749

namespace A392421

/-- `∑{#}[n, C(#, 2)-C(floor(n/2), 2)]` -/
def P2273402700383865749.Spec : Prop :=
  ∀ n, P2273402700383865749.a n = A392421 (n + 1)

end A392421

/-!
# A392423: Powers k^m, m > 1, odd k that are neither squarefree nor squareful.

The programs for A392423, there is no canonical definition to state claims against.
-/

/-! ## A392423.P8231417787444448555

`∩[A389678(n+1), A395674(n+1)]`
-/

namespace A392423.P8231417787444448555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389678 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P8231417787444448555

/-! ## A392423.P11163206828515710117

`∩[A389695(n+1), A395674(n+1)]`
-/

namespace A392423.P11163206828515710117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389695 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P11163206828515710117

/-! ## A392423.P7217156015941148036

`∩[A386762(n+1), A395674(n+1)]`
-/

namespace A392423.P7217156015941148036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P7217156015941148036

/-! ## A392423.P5918277962787885289

`∩[A216419(n+1), A386762(n+1)]`
-/

namespace A392423.P5918277962787885289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P5918277962787885289

/-! ## A392423.P15961468634079472589

`∩[A216419(n+1), A389678(n+1)]`
-/

namespace A392423.P15961468634079472589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P15961468634079472589

/-! ## A392423.P10800433607134781367

`∩[A216419(n+1), A389695(n+1)]`
-/

namespace A392423.P10800433607134781367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216419 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P10800433607134781367

/-! ## A392423.P9490789277481133836

`∩[A075109(n+1), A386762(n+1)]`
-/

namespace A392423.P9490789277481133836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P9490789277481133836

/-! ## A392423.P6236590426190701398

`∩[A075109(n+1), A389678(n+1)]`
-/

namespace A392423.P6236590426190701398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P6236590426190701398

/-! ## A392423.P17525118614710878037

`∩[A075109(n+1), A389695(n+1)]`
-/

namespace A392423.P17525118614710878037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075109 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P17525118614710878037

/-! ## A392423.P14373107234876945627

`∩[A363217(n+1), A386762(n+1)]`
-/

namespace A392423.P14373107234876945627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P14373107234876945627

/-! ## A392423.P5928418781866266730

`∩[A363217(n+1), A389678(n+1)]`
-/

namespace A392423.P5928418781866266730
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P5928418781866266730

/-! ## A392423.P9340768098808445151

`∩[A363217(n+1), A389695(n+1)]`
-/

namespace A392423.P9340768098808445151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P9340768098808445151

/-! ## A392423.P18138036024459018278

`∩[A062739(n+1), A386762(n+1)]`
-/

namespace A392423.P18138036024459018278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P18138036024459018278

/-! ## A392423.P4479621528061589058

`∩[A062739(n+1), A389678(n+1)]`
-/

namespace A392423.P4479621528061589058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P4479621528061589058

/-! ## A392423.P9571421414417871773

`∩[A062739(n+1), A389695(n+1)]`
-/

namespace A392423.P9571421414417871773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062739 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P9571421414417871773

/-! ## A392423.P12278766016991782096

`∩[A390823(n+1), A395674(n+1)]`
-/

namespace A392423.P12278766016991782096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395674 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P12278766016991782096

/-! ## A392423.P2243287853206514675

`∩[A348749(n+1), A386762(n+1)]`
-/

namespace A392423.P2243287853206514675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P2243287853206514675

/-! ## A392423.P13997832622234690197

`∩[A348749(n+1), A389678(n+1)]`
-/

namespace A392423.P13997832622234690197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389678 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P13997832622234690197

/-! ## A392423.P6678341617793907317

`∩[A348749(n+1), A389695(n+1)]`
-/

namespace A392423.P6678341617793907317
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389695 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P6678341617793907317

/-! ## A392423.P5870977597474109498

`∩[A348749(n+1), A390379(n+1)]`
-/

namespace A392423.P5870977597474109498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348749 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392423.P5870977597474109498

/-!
# A392424: Powers k^m, m > 1, of even k that are neither squarefree nor squareful.

The programs for A392424, there is no canonical definition to state claims against.
-/

/-! ## A392424.P12885202154915028150

`∩[A386762(n+1), A391756(n+1)]`
-/

namespace A392424.P12885202154915028150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391756 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392424.P12885202154915028150

/-! ## A392424.P9374121020772465827

`∩[A075090(n+1), A386762(n+1)]`
-/

namespace A392424.P9374121020772465827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075090 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392424.P9374121020772465827

/-! ## A392424.P14502197031802531776

`∩[A386762(n+1), A395067(n+1)]`
-/

namespace A392424.P14502197031802531776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395067 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392424.P14502197031802531776

/-! ## A392424.P3016598337660458847

`∩[A390823(n+1), A395067(n+1)]`
-/

namespace A392424.P3016598337660458847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395067 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392424.P3016598337660458847

/-! ## A392424.P15481793708992852954

`∩[A363216(n+1), A386762(n+1)]`
-/

namespace A392424.P15481793708992852954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363216 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392424.P15481793708992852954

/-! ## A392424.P17209647632343463178

`∩[A386762(n+1), A390010(n+1)]`
-/

namespace A392424.P17209647632343463178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390010 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392424.P17209647632343463178

/-! ## A392424.P958060596904835525

`filter[A386762(n+1), A323170(#)]`
-/

namespace A392424.P958060596904835525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323170 (f1 j).toNat = 1) n)

end

end A392424.P958060596904835525

/-! ## A392424.P10046316457816401175

`filter[A386762(n+1), A354097(#)]`
-/

namespace A392424.P10046316457816401175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354097 (f1 j).toNat = 1) n)

end

end A392424.P10046316457816401175

/-!
# A392425: Number of vertices in a complete bipartite graph where the vertices in the two parts are placed on opposite sides of a parabola at integer x coordinates |x| = 1, 2, ...n.

The programs for A392425, there is no canonical definition to state claims against.
-/

/-! ## A392425.P9320803259298713737

`A392427(n+1)-A392426(n+1)+1`
-/

namespace A392425.P9320803259298713737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392427 (n + 1) - A392426 (n + 1) + 1

end

end A392425.P9320803259298713737

/-! ## A392425.P8364256238315687912

`∑[∑[A391795(2*n)]]+1`
-/

namespace A392425.P8364256238315687912
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391795 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A392425.P8364256238315687912

/-!
# A392426: Number of finite regions in a complete bipartite graph where the vertices in the two parts are placed on opposite sides of a parabola at integer x coordinates |x| = 1, 2, ...n.

The programs for A392426, there is no canonical definition to state claims against.
-/

/-! ## A392426.P11550215648156183895

`A392427(n+1)-A392425(n+1)+1`
-/

namespace A392426.P11550215648156183895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392427 (n + 1) - A392425 (n + 1) + 1

end

end A392426.P11550215648156183895

/-! ## A392426.P6537062830520960478

`A392427(n+1)+1-A392425(n+1)`
-/

namespace A392426.P6537062830520960478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392427 (n + 1) + 1 - A392425 (n + 1)

end

end A392426.P6537062830520960478

/-! ## A392426.P2209039239732496678

`A020725(A392427(n+1))-A392425(n+1)`
-/

namespace A392426.P2209039239732496678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A392427 (n + 1)).toNat - A392425 (n + 1)

end

end A392426.P2209039239732496678

/-!
# A392427: Number of edges in a complete bipartite graph where the vertices in the two parts are placed on opposite sides of a parabola at integer x coordinates |x| = 1, 2, ...n.

The programs for A392427, there is no canonical definition to state claims against.
-/

/-! ## A392427.P13246575496727716314

`A392425(n+1)+A392426(n+1)-1`
-/

namespace A392427.P13246575496727716314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392425 (n + 1) + A392426 (n + 1) - 1

end

end A392427.P13246575496727716314

/-!
# A392428: a(n) = Sum_{k=0..floor(2*n/3)} binomial(2*k,2*n-3*k).

The programs for A392428, the canonical program `A392428.P14076019216513898389` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392428 has offset 0).

The definition of A392428 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(2*#, 2*n-3*#)]` (program `A392428.P14076019216513898389`, by `A392428.P14076019216513898389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392428.P16183341018337178144

`ogf((1-2x^2)/(1-4x^2-x^3+2x^4-x^5))`
-/

namespace A392428.P16183341018337178144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2] [1, 0, -4, -1, 2, -1] n

end

end A392428.P16183341018337178144

namespace A392428

/-- `ogf((1-2x^2)/(1-4x^2-x^3+2x^4-x^5))` -/
def P16183341018337178144.Spec : Prop :=
  ∀ n, P16183341018337178144.a n = A392428 n

end A392428

/-! ## A392428.P17500773232252830925

`4*a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1, a(4)=6`
-/

namespace A392428.P17500773232252830925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 1, 6] fun n a =>
  4 * a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A392428.P17500773232252830925

namespace A392428

/-- `4*a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P17500773232252830925.Spec : Prop :=
  ∀ n, P17500773232252830925.a n = A392428 n

end A392428

/-! ## A392428.P14076019216513898389

`∑{#}[floor(2*n/3), C(2*#, 2*n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392428

/-- `∑{#}[floor(2*n/3), C(2*#, 2*n-3*#)]` -/
def P14076019216513898389.Spec : Prop :=
  ∀ n, (P14076019216513898389.a n : ℤ) = A392428 n

theorem P14076019216513898389.correct : P14076019216513898389.Spec := by
  intro n
  simp only [A392428]

end A392428

/-! ## A392428.P11172920829057917155

`A052920(4*n)`
-/

namespace A392428.P11172920829057917155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (4 * n)

end

end A392428.P11172920829057917155

namespace A392428

/-- `A052920(4*n)` -/
def P11172920829057917155.Spec : Prop :=
  ∀ n, P11172920829057917155.a n = A392428 n

end A392428

/-!
# A392429: a(n) = Sum_{k=0..floor(2*n/5)} binomial(2*k,2*n-5*k).

The programs for A392429, the canonical program `A392429.P3672733301246797280` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392429 has offset 0).

The definition of A392429 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*#, 2*n-5*#)]` (program `A392429.P3672733301246797280`, by `A392429.P3672733301246797280.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392429.P7193628213570142124

`4*a(n-3)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2, a(4)=0, a(5)=1, a(6)=6`
-/

namespace A392429.P7193628213570142124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2, 0, 1, 6] fun n a =>
  4 * a (n - 3) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A392429.P7193628213570142124

namespace A392429

/-- `4*a(n-3)+a(n-5)-2*a(n-6)+a(n-7)` -/
def P7193628213570142124.Spec : Prop :=
  ∀ n, P7193628213570142124.a n = A392429 n

end A392429

/-! ## A392429.P16732803887100696059

`ogf((1-2x^3)/(1-4x^3-x^5+2x^6-x^7))`
-/

namespace A392429.P16732803887100696059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -2] [1, 0, 0, -4, 0, -1, 2, -1] n

end

end A392429.P16732803887100696059

namespace A392429

/-- `ogf((1-2x^3)/(1-4x^3-x^5+2x^6-x^7))` -/
def P16732803887100696059.Spec : Prop :=
  ∀ n, P16732803887100696059.a n = A392429 n

end A392429

/-! ## A392429.P3672733301246797280

`∑{#}[floor(2*n/5), C(2*#, 2*n-5*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392429

/-- `∑{#}[floor(2*n/5), C(2*#, 2*n-5*#)]` -/
def P3672733301246797280.Spec : Prop :=
  ∀ n, (P3672733301246797280.a n : ℤ) = A392429 n

theorem P3672733301246797280.correct : P3672733301246797280.Spec := by
  intro n
  simp only [A392429]

end A392429

/-! ## A392429.P14307219283003824978

`A369816(4*n)`
-/

namespace A392429.P14307219283003824978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369816 (4 * n)

end

end A392429.P14307219283003824978

namespace A392429

/-- `A369816(4*n)` -/
def P14307219283003824978.Spec : Prop :=
  ∀ n, P14307219283003824978.a n = A392429 n

end A392429

/-!
# A392430: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*k,2*n-7*k).

The programs for A392430, the canonical program `A392430.P14355003440480392453` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392430 has offset 0).

The definition of A392430 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*#, 2*n-7*#)]` (program `A392430.P14355003440480392453`, by `A392430.P14355003440480392453.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392430.P453624865674544716

`4*a(n-4)+a(n-7)-2*a(n-8)+a(n-9)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=2, a(5)=0, a(6)=0, a(7)=1, a(8)=6`
-/

namespace A392430.P453624865674544716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 2, 0, 0, 1, 6] fun n a =>
  4 * a (n - 4) + a (n - 7) - 2 * a (n - 8) + a (n - 9)

end

end A392430.P453624865674544716

namespace A392430

/-- `4*a(n-4)+a(n-7)-2*a(n-8)+a(n-9)` -/
def P453624865674544716.Spec : Prop :=
  ∀ n, P453624865674544716.a n = A392430 n

end A392430

/-! ## A392430.P16827258986445197352

`ogf((1-2x^4)/(1-4x^4-x^7+2x^8-x^9))`
-/

namespace A392430.P16827258986445197352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, -2] [1, 0, 0, 0, -4, 0, 0, -1, 2, -1] n

end

end A392430.P16827258986445197352

namespace A392430

/-- `ogf((1-2x^4)/(1-4x^4-x^7+2x^8-x^9))` -/
def P16827258986445197352.Spec : Prop :=
  ∀ n, P16827258986445197352.a n = A392430 n

end A392430

/-! ## A392430.P14355003440480392453

`∑{#}[floor(2*n/7), C(2*#, 2*n-7*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392430

/-- `∑{#}[floor(2*n/7), C(2*#, 2*n-7*#)]` -/
def P14355003440480392453.Spec : Prop :=
  ∀ n, (P14355003440480392453.a n : ℤ) = A392430 n

theorem P14355003440480392453.correct : P14355003440480392453.Spec := by
  intro n
  simp only [A392430]

end A392430

/-!
# A392431: a(n) = Sum_{k=0..2*n} binomial(3*k,2*n-k).

The programs for A392431, the canonical program `A392431.P10017967093858917648` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392431 has offset 0).

The definition of A392431 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[2*n, C(3*#, 2*n-#)]` (program `A392431.P10017967093858917648`, by `A392431.P10017967093858917648.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392431.P12763375000118028300

`ogf((1-3x-x^2)/(1-7x+x^2-3x^3+x^4))`
-/

namespace A392431.P12763375000118028300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -1] [1, -7, 1, -3, 1] n

end

end A392431.P12763375000118028300

namespace A392431

/-- `ogf((1-3x-x^2)/(1-7x+x^2-3x^3+x^4))` -/
def P12763375000118028300.Spec : Prop :=
  ∀ n, P12763375000118028300.a n = A392431 n

end A392431

/-! ## A392431.P8691648750353875342

`7*a(n-1)-a(n-2)+3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=26, a(3)=181`
-/

namespace A392431.P8691648750353875342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 26, 181] fun n a =>
  7 * a (n - 1) - a (n - 2) + 3 * a (n - 3) - a (n - 4)

end

end A392431.P8691648750353875342

namespace A392431

/-- `7*a(n-1)-a(n-2)+3*a(n-3)-a(n-4)` -/
def P8691648750353875342.Spec : Prop :=
  ∀ n, P8691648750353875342.a n = A392431 n

end A392431

/-! ## A392431.P12075987087560926837

`A003269(6*n+1)`
-/

namespace A392431.P12075987087560926837
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003269 (6 * n + 1)

end

end A392431.P12075987087560926837

namespace A392431

/-- `A003269(6*n+1)` -/
def P12075987087560926837.Spec : Prop :=
  ∀ n, P12075987087560926837.a n = A392431 n

end A392431

/-! ## A392431.P10017967093858917648

`∑{#}[2*n, C(3*#, 2*n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392431

/-- `∑{#}[2*n, C(3*#, 2*n-#)]` -/
def P10017967093858917648.Spec : Prop :=
  ∀ n, (P10017967093858917648.a n : ℤ) = A392431 n

theorem P10017967093858917648.correct : P10017967093858917648.Spec := by
  intro n
  simp only [A392431]

end A392431

/-! ## A392431.P1322815531447046922

`A099234(2*n)`
-/

namespace A392431.P1322815531447046922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099234 (2 * n)

end

end A392431.P1322815531447046922

namespace A392431

/-- `A099234(2*n)` -/
def P1322815531447046922.Spec : Prop :=
  ∀ n, P1322815531447046922.a n = A392431 n

end A392431

/-! ## A392431.P2204847023044672675

`A052535(3*n)`
-/

namespace A392431.P2204847023044672675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052535 (3 * n)

end

end A392431.P2204847023044672675

namespace A392431

/-- `A052535(3*n)` -/
def P2204847023044672675.Spec : Prop :=
  ∀ n, P2204847023044672675.a n = A392431 n

end A392431

/-! ## A392431.P1038502375417485939

`A017898(A016957(n))`
-/

namespace A392431.P1038502375417485939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017898 (A016957 n).toNat

end

end A392431.P1038502375417485939

namespace A392431

/-- `A017898(A016957(n))` -/
def P1038502375417485939.Spec : Prop :=
  ∀ n, P1038502375417485939.a n = A392431 n

end A392431

/-! ## A392431.P8248042427515918033

`A122522(A017533(n))`
-/

namespace A392431.P8248042427515918033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122522 (A017533 n).toNat

end

end A392431.P8248042427515918033

namespace A392431

/-- `A122522(A017533(n))` -/
def P8248042427515918033.Spec : Prop :=
  ∀ n, P8248042427515918033.a n = A392431 n

end A392431

/-! ## A392431.P5390330065414792415

`A226517(A017653(n))`
-/

namespace A392431.P5390330065414792415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226517 (A017653 n).toNat

end

end A392431.P5390330065414792415

namespace A392431

/-- `A226517(A017653(n))` -/
def P5390330065414792415.Spec : Prop :=
  ∀ n, P5390330065414792415.a n = A392431 n

end A392431

/-! ## A392431.P2782682735025118542

`A099233(A052905(2*n+1)+1)`
-/

namespace A392431.P2782682735025118542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099233 (A052905 (2 * n + 1) + 1).toNat

end

end A392431.P2782682735025118542

namespace A392431

/-- `A099233(A052905(2*n+1)+1)` -/
def P2782682735025118542.Spec : Prop :=
  ∀ n, P2782682735025118542.a n = A392431 n

end A392431

/-!
# A392432: a(n) = Sum_{k=0..floor(2*n/3)} binomial(3*k,2*n-3*k).

The programs for A392432, the canonical program `A392432.P9461797818620958663` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392432 has offset 0).

The definition of A392432 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(3*#, 2*n-3*#)]` (program `A392432.P9461797818620958663`, by `A392432.P9461797818620958663.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392432.P7166805552873106205

`ogf((1-3x^2-x^3)/(1-6x^2-3x^3+3x^4-3x^5+x^6))`
-/

namespace A392432.P7166805552873106205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -3, -1] [1, 0, -6, -3, 3, -3, 1] n

end

end A392432.P7166805552873106205

namespace A392432

/-- `ogf((1-3x^2-x^3)/(1-6x^2-3x^3+3x^4-3x^5+x^6))` -/
def P7166805552873106205.Spec : Prop :=
  ∀ n, P7166805552873106205.a n = A392432 n

end A392432

/-! ## A392432.P15515989790877378272

`6*a(n-2)+3*a(n-3)-3*a(n-4)+3*a(n-5)-a(n-6)` with `a(0)=1, a(1)=0, a(2)=3, a(3)=2, a(4)=15, a(5)=24`
-/

namespace A392432.P15515989790877378272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3, 2, 15, 24] fun n a =>
  6 * a (n - 2) + 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) - a (n - 6)

end

end A392432.P15515989790877378272

namespace A392432

/-- `6*a(n-2)+3*a(n-3)-3*a(n-4)+3*a(n-5)-a(n-6)` -/
def P15515989790877378272.Spec : Prop :=
  ∀ n, P15515989790877378272.a n = A392432 n

end A392432

/-! ## A392432.P9461797818620958663

`∑{#}[floor(2*n/3), C(3*#, 2*n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392432

/-- `∑{#}[floor(2*n/3), C(3*#, 2*n-3*#)]` -/
def P9461797818620958663.Spec : Prop :=
  ∀ n, (P9461797818620958663.a n : ℤ) = A392432 n

theorem P9461797818620958663.correct : P9461797818620958663.Spec := by
  intro n
  simp only [A392432]

end A392432

/-! ## A392432.P5732866399335882155

`A115055(2*(n+1))`
-/

namespace A392432.P5732866399335882155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115055 (2 * (n + 1))

end

end A392432.P5732866399335882155

namespace A392432

/-- `A115055(2*(n+1))` -/
def P5732866399335882155.Spec : Prop :=
  ∀ n, P5732866399335882155.a n = A392432 n

end A392432

/-!
# A392433: a(n) = Sum_{k=0..floor(n/2)} binomial(3*k,2*n-4*k).

The programs for A392433, the canonical program `A392433.P1134898181162821299` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392433 has offset 0).

The definition of A392433 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(3*#, 2*n-4*#)]` (program `A392433.P1134898181162821299`, by `A392433.P1134898181162821299.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392433.P10798948901557691265

`ogf((1-x^2-3x^3)/(1-2x^2-6x^3+x^4-3x^5+3x^6-x^7))`
-/

namespace A392433.P10798948901557691265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, -3] [1, 0, -2, -6, 1, -3, 3, -1] n

end

end A392433.P10798948901557691265

namespace A392433

/-- `ogf((1-x^2-3x^3)/(1-2x^2-6x^3+x^4-3x^5+3x^6-x^7))` -/
def P10798948901557691265.Spec : Prop :=
  ∀ n, P10798948901557691265.a n = A392433 n

end A392433

/-! ## A392433.P1134898181162821299

`∑{#}[floor(n/2), C(3*#, 2*n-4*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392433

/-- `∑{#}[floor(n/2), C(3*#, 2*n-4*#)]` -/
def P1134898181162821299.Spec : Prop :=
  ∀ n, (P1134898181162821299.a n : ℤ) = A392433 n

theorem P1134898181162821299.correct : P1134898181162821299.Spec := by
  intro n
  simp only [A392433]

end A392433

/-! ## A392433.P7928443320864027511

`A369815(6*n)`
-/

namespace A392433.P7928443320864027511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369815 (6 * n)

end

end A392433.P7928443320864027511

namespace A392433

/-- `A369815(6*n)` -/
def P7928443320864027511.Spec : Prop :=
  ∀ n, P7928443320864027511.a n = A392433 n

end A392433

/-!
# A392434: a(n) = Sum_{k=0..floor(2*n/5)} binomial(3*k,2*n-5*k).

The programs for A392434, the canonical program `A392434.P18344688683824227365` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392434 has offset 0).

The definition of A392434 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(3*#, 2*n-5*#)]` (program `A392434.P18344688683824227365`, by `A392434.P18344688683824227365.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392434.P2106580498211228909

`ogf((1-3x^3-x^4)/(1-6x^3-2x^4-x^5+3x^6-3x^7+x^8))`
-/

namespace A392434.P2106580498211228909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -3, -1] [1, 0, 0, -6, -2, -1, 3, -3, 1] n

end

end A392434.P2106580498211228909

namespace A392434

/-- `ogf((1-3x^3-x^4)/(1-6x^3-2x^4-x^5+3x^6-3x^7+x^8))` -/
def P2106580498211228909.Spec : Prop :=
  ∀ n, P2106580498211228909.a n = A392434 n

end A392434

/-! ## A392434.P18344688683824227365

`∑{#}[floor(2*n/5), C(3*#, 2*n-5*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392434

/-- `∑{#}[floor(2*n/5), C(3*#, 2*n-5*#)]` -/
def P18344688683824227365.Spec : Prop :=
  ∀ n, (P18344688683824227365.a n : ℤ) = A392434 n

theorem P18344688683824227365.correct : P18344688683824227365.Spec := by
  intro n
  simp only [A392434]

end A392434

/-!
# A392435: a(n) = Sum_{k=0..floor(n/3)} binomial(3*k,2*n-6*k).

The programs for A392435, the canonical program `A392435.P4079056067251488163` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392435 has offset 0).

The definition of A392435 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(3*#, 2*n-6*#)]` (program `A392435.P4079056067251488163`, by `A392435.P4079056067251488163.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392435.P9681363083314791610

`ogf((1-x^3-3x^4)/(1-2x^3-6x^4+x^6-3x^7+3x^8-x^9))`
-/

namespace A392435.P9681363083314791610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1, -3] [1, 0, 0, -2, -6, 0, 1, -3, 3, -1] n

end

end A392435.P9681363083314791610

namespace A392435

/-- `ogf((1-x^3-3x^4)/(1-2x^3-6x^4+x^6-3x^7+3x^8-x^9))` -/
def P9681363083314791610.Spec : Prop :=
  ∀ n, P9681363083314791610.a n = A392435 n

end A392435

/-! ## A392435.P4079056067251488163

`∑{#}[floor(n/3), C(3*#, 2*n-6*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392435

/-- `∑{#}[floor(n/3), C(3*#, 2*n-6*#)]` -/
def P4079056067251488163.Spec : Prop :=
  ∀ n, (P4079056067251488163.a n : ℤ) = A392435 n

theorem P4079056067251488163.correct : P4079056067251488163.Spec := by
  intro n
  simp only [A392435]

end A392435

/-!
# A392436: a(n) = Sum_{k=0..floor(2*n/7)} binomial(3*k,2*n-7*k).

The programs for A392436, the canonical program `A392436.P3660058722768972547` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392436 has offset 0).

The definition of A392436 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(3*#, 2*n-7*#)]` (program `A392436.P3660058722768972547`, by `A392436.P3660058722768972547.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392436.P14251509754067326133

`ogf((1-3x^4-x^5)/(1-6x^4-2x^5-x^7+3x^8-3x^9+x^10))`
-/

namespace A392436.P14251509754067326133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, -3, -1] [1, 0, 0, 0, -6, -2, 0, -1, 3, -3, 1] n

end

end A392436.P14251509754067326133

namespace A392436

/-- `ogf((1-3x^4-x^5)/(1-6x^4-2x^5-x^7+3x^8-3x^9+x^10))` -/
def P14251509754067326133.Spec : Prop :=
  ∀ n, P14251509754067326133.a n = A392436 n

end A392436

/-! ## A392436.P3660058722768972547

`∑{#}[floor(2*n/7), C(3*#, 2*n-7*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392436

/-- `∑{#}[floor(2*n/7), C(3*#, 2*n-7*#)]` -/
def P3660058722768972547.Spec : Prop :=
  ∀ n, (P3660058722768972547.a n : ℤ) = A392436 n

theorem P3660058722768972547.correct : P3660058722768972547.Spec := by
  intro n
  simp only [A392436]

end A392436

/-!
# A392438: 2-composable numbers: even numbers k for which k/2 is a sum of the other nontrivial divisors of k.

The programs for A392438, there is no canonical definition to state claims against.
-/

/-! ## A392438.P13892965872522795840

`lt[1, A211111(gcd(n, n%2))]`
-/

namespace A392438.P13892965872522795840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211111 (Nat.gcd n (n % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A392438.P13892965872522795840

/-! ## A392438.P10029786581134789716

`lt[A006519(n+1), sqrt(A211111(n))]`
-/

namespace A392438.P10029786581134789716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n + 1)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A211111 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A392438.P10029786581134789716

/-! ## A392438.P7534415776248448784

`lt[A327832(n+1), sqrt(A211111(n))]`
-/

namespace A392438.P7534415776248448784
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327832 (n + 1)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A211111 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A392438.P7534415776248448784

/-! ## A392438.P8671597062617185851

`lt[A000420(A007814(n+1)), A211111(n)]`
-/

namespace A392438.P8671597062617185851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000420 (A007814 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211111 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392438.P8671597062617185851

/-! ## A392438.P12995690650960592561

`lt[A003215(A166586(n+2)), A211111(n)]`
-/

namespace A392438.P12995690650960592561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003215 (A166586 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211111 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392438.P12995690650960592561

/-! ## A392438.P17257300364197840576

`lt[A008000(A007814(n+1)²), A211111(n)]`
-/

namespace A392438.P17257300364197840576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008000 (A007814 (n + 1) ^ 2).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211111 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392438.P17257300364197840576

/-! ## A392438.P134280810836910409

`lt[A327832(A003415(2*(n+1))), A211111(n)]`
-/

namespace A392438.P134280810836910409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327832 (A003415 (2 * (n + 1))).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211111 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392438.P134280810836910409

/-!
# A392439: Prime numbers p whose predecessor k = (p - 1) is a composable number (A392440).

The programs for A392439, there is no canonical definition to state claims against.
-/

/-! ## A392439.P1854061124613296583

`record[A008472(A136446(n+1)+1)]`
-/

namespace A392439.P1854061124613296583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A136446 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392439.P1854061124613296583

/-! ## A392439.P6428418100989678

`record[A020639(1+A136446(n+1))]`
-/

namespace A392439.P6428418100989678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (1 + A136446 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392439.P6428418100989678

/-! ## A392439.P1277859295879630737

`record[A135682(A136446(1+n)+1)]`
-/

namespace A392439.P1277859295879630737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135682 (A136446 (1 + n) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392439.P1277859295879630737

/-! ## A392439.P12225511541175081762

`record[A008472(A392438(n+1)+1)]`
-/

namespace A392439.P12225511541175081762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008472 (A392438 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392439.P12225511541175081762

/-! ## A392439.P5901223809105403571

`∩[A136446(n+1)+1, A000040(n+1)]`
-/

namespace A392439.P5901223809105403571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136446 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392439.P5901223809105403571

/-! ## A392439.P3022588351463813845

`∩[A392438(n+1)+1, A000040(n+1)]`
-/

namespace A392439.P3022588351463813845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392438 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392439.P3022588351463813845

/-!
# A392440: Numbers k > 1 with at least one nontrivial divisor 1 < d < k such that the largest proper divisor is the sum of a subset of the other nontrivial divisors of k.

The programs for A392440, there is no canonical definition to state claims against.
-/

/-! ## A392440.P7814918746388476246

`∪[A392437(n+1), A392438(n+1)]`
-/

namespace A392440.P7814918746388476246
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392437 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392438 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392440.P7814918746388476246

/-!
# A392441: a(n) is the sum of n consecutive triangular numbers immediately preceding a triangular number T(k), which is also equal to the sum of n-1 consecutive triangular numbers immediately following T(k).

The programs for A392441, the canonical program `A392441.P6831337844868276793` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392441 has offset 1).

The definition of A392441 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392441.P6831337844868276793

`ogf((36x+145x^2+58x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392441

/-- `ogf((36x+145x^2+58x^3+x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P6831337844868276793.Spec : Prop :=
  ∀ n, P6831337844868276793.a n = A392441 (n + 1)

theorem P6831337844868276793.correct : P6831337844868276793.Spec := by
  intro n
  simp only [A392441, Nat.add_sub_cancel]

end A392441

/-! ## A392441.P12375707478178903987

`(n+1)*n*(12*(n+1)^3+6*(n+1)²-5*(n+1)-2)/6`
-/

namespace A392441.P12375707478178903987
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * n : ℤ) * ((12 * (n + 1) ^ 3 + 6 * (n + 1) ^ 2 : ℤ) - (5 * (n + 1) : ℤ) - 2) : ℚ) / 6

end

end A392441.P12375707478178903987

namespace A392441

/-- `(n+1)*n*(12*(n+1)^3+6*(n+1)²-5*(n+1)-2)/6` -/
def P12375707478178903987.Spec : Prop :=
  ∀ n, P12375707478178903987.a n = (A392441 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12375707478178903987.correct : P12375707478178903987.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392441, Nat.add_sub_cancel, A392441.P12375707478178903987.a, A392441.P6831337844868276793.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A392441

/-! ## A392441.P946466060306480179

`∑[A016754(n)*A085787(2*n)]`
-/

namespace A392441.P946466060306480179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n * A085787 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392441.P946466060306480179

namespace A392441

/-- `∑[A016754(n)*A085787(2*n)]` -/
def P946466060306480179.Spec : Prop :=
  ∀ n, P946466060306480179.a n = A392441 (n + 1)

end A392441

/-!
# A392442: Number of vertices in a complete bipartite graph where the vertices in the two parts are placed on opposite sides of a parabola at integer y coordinates y = 1, 2, ...n.

The programs for A392442, there is no canonical definition to state claims against.
-/

/-! ## A392442.P5939893716538955307

`A392444(n+1)-A392443(n+1)+1`
-/

namespace A392442.P5939893716538955307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392444 (n + 1) - A392443 (n + 1) + 1

end

end A392442.P5939893716538955307

/-! ## A392442.P7608496014696614633

`A392444(n+1)+1-A392443(n+1)`
-/

namespace A392442.P7608496014696614633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392444 (n + 1) + 1 - A392443 (n + 1)

end

end A392442.P7608496014696614633

/-! ## A392442.P15502497144944352999

`A392444(n+1)-A023443(A392443(n+1))`
-/

namespace A392442.P15502497144944352999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392444 (n + 1) - A023443 (A392443 (n + 1)).toNat

end

end A392442.P15502497144944352999

/-!
# A392443: Number of finite regions in a complete bipartite graph where the vertices in the two parts are placed on opposite sides of a parabola at integer y coordinates y = 1, 2, ...n.

The programs for A392443, there is no canonical definition to state claims against.
-/

/-! ## A392443.P3560746744341787931

`A392444(n+1)-A392442(n+1)+1`
-/

namespace A392443.P3560746744341787931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392444 (n + 1) - A392442 (n + 1) + 1

end

end A392443.P3560746744341787931

/-! ## A392443.P9410988000316754105

`A392444(n+1)+1-A392442(n+1)`
-/

namespace A392443.P9410988000316754105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392444 (n + 1) + 1 - A392442 (n + 1)

end

end A392443.P9410988000316754105

/-!
# A392444: Number of edges in a complete bipartite graph where the vertices in the two parts are placed on opposite sides of a parabola at integer y coordinates y = 1, 2, ...n.

The programs for A392444, there is no canonical definition to state claims against.
-/

/-! ## A392444.P7781107624301978284

`A392442(n+1)+A392443(n+1)-1`
-/

namespace A392444.P7781107624301978284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392442 (n + 1) + A392443 (n + 1) - 1

end

end A392444.P7781107624301978284

/-! ## A392444.P13365536149270968698

`A392442(n+1)+A392443(n+1)-1`
-/

namespace A392444.P13365536149270968698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392442 (n + 1) + (A392443 (n + 1) - 1)

end

end A392444.P13365536149270968698

/-!
# A392445: Irregular triangle read by rows: T(n, k) is the number of factorizations of n into k factors (where 0 < k <= Omega(n)) that are inequivalent under toroidal symmetry.

The programs for A392445, there is no canonical definition to state claims against.
-/

/-! ## A392445.P6884954729633825468

`A327168(A327156(3*n+5)+A000045(n))`
-/

namespace A392445.P6884954729633825468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327168 (A327156 (3 * n + 5) + A000045 n).toNat

end

end A392445.P6884954729633825468

/-! ## A392445.P8737834104920051104

`A136756(A005838(2*n+1)*A240573(n))`
-/

namespace A392445.P8737834104920051104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136756 (A005838 (2 * n + 1) * A240573 n).toNat

end

end A392445.P8737834104920051104

/-! ## A392445.P6463907065994561510

`A046951(A137743(n+4)+A048407(2*n+1))`
-/

namespace A392445.P6463907065994561510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (A137743 (n + 4) + A048407 (2 * n + 1)).toNat

end

end A392445.P6463907065994561510

/-! ## A392445.P3610506373720884227

`and(2, A389961(n+1))!`
-/

namespace A392445.P3610506373720884227
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.land 2 (A389961 (n + 1))).toNat

end

end A392445.P3610506373720884227

/-! ## A392445.P2449688378023332127

`A279496(or(72, lt[∑{e}[n, #], 2]))`
-/

namespace A392445.P2449688378023332127
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279496 (Nat.lor 72 (SequenceMachineLib.nth (fun j => f1 j < f3 j) n))

end

end A392445.P2449688378023332127

/-!
# A392446: Toroidal factorizations: row sums of A392445.

The programs for A392446, there is no canonical definition to state claims against.
-/

/-! ## A392446.P11880378497801046628

`A125749(A050340(n+2))`
-/

namespace A392446.P11880378497801046628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125749 (A050340 (n + 2)).toNat

end

end A392446.P11880378497801046628

/-! ## A392446.P16382297232005689565

`A111890(A339318(n+2))`
-/

namespace A392446.P16382297232005689565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111890 (A339318 (n + 2)).toNat

end

end A392446.P16382297232005689565

/-! ## A392446.P16493907149094082524

`A029837((A218320(n+2)+1)!)`
-/

namespace A392446.P16493907149094082524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (Nat.factorial (A218320 (n + 2) + 1).toNat)

end

end A392446.P16493907149094082524

/-! ## A392446.P16014456176258509532

`round(sqrt(A138620(A316223(n+2))-1))+1`
-/

namespace A392446.P16014456176258509532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A138620 (A316223 (n + 2)).toNat - 1 : ℝ)) + 1

end

end A392446.P16014456176258509532

/-!
# A392447: The number of exponential divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

The programs for A392447, the canonical program `A392447.P17136003501786067849` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392447 has offset 1).

The definition of A392447 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392447.P17136003501786067849

`∏{e}[1+n, val(#, 2)+1]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392447

/-- `∏{e}[1+n, val(#, 2)+1]` -/
def P17136003501786067849.Spec : Prop :=
  ∀ n, (P17136003501786067849.a n : ℤ) = A392447 (n + 1)

theorem P17136003501786067849.correct : P17136003501786067849.Spec := by
  intro n
  simp only [A392447, Nat.add_sub_cancel]

end A392447

/-! ## A392447.P15993593853555024661

`∏{p}[n+1, val(val((n+1)², #), 2)]`
-/

namespace A392447.P15993593853555024661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (SequenceMachineLib.valuation ((n + 1) ^ 2) p) 2

end

end A392447.P15993593853555024661

namespace A392447

/-- `∏{p}[n+1, val(val((n+1)², #), 2)]` -/
def P15993593853555024661.Spec : Prop :=
  ∀ n, (P15993593853555024661.a n : ℤ) = A392447 (n + 1)

end A392447

/-! ## A392447.P3600637679631031645

`∏{e}[1+n, A001511(#)]`
-/

namespace A392447.P3600637679631031645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A001511 (Nat.factorization (f1 n) p)

end

end A392447.P3600637679631031645

namespace A392447

/-- `∏{e}[1+n, A001511(#)]` -/
def P3600637679631031645.Spec : Prop :=
  ∀ n, P3600637679631031645.a n = A392447 (n + 1)

end A392447

/-! ## A392447.P10116639282815280058

`A392628((n+1)/∏{p}[n+1, #])`
-/

namespace A392447.P10116639282815280058
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392628 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ))).toNat

end

end A392447.P10116639282815280058

namespace A392447

/-- `A392628((n+1)/∏{p}[n+1, #])` -/
def P10116639282815280058.Spec : Prop :=
  ∀ n, P10116639282815280058.a n = A392447 (n + 1)

end A392447

/-! ## A392447.P13910895249198644274

`A049419(A365296(n+1))`
-/

namespace A392447.P13910895249198644274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049419 (A365296 (n + 1)).toNat

end

end A392447.P13910895249198644274

namespace A392447

/-- `A049419(A365296(n+1))` -/
def P13910895249198644274.Spec : Prop :=
  ∀ n, P13910895249198644274.a n = A392447 (n + 1)

end A392447

/-! ## A392447.P14884221078835404688

`A049419(n+1)/A368979(n+1)`
-/

namespace A392447.P14884221078835404688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A049419 (n + 1) : ℚ) / (A368979 (n + 1) : ℚ)

end

end A392447.P14884221078835404688

namespace A392447

/-- `A049419(n+1)/A368979(n+1)` -/
def P14884221078835404688.Spec : Prop :=
  ∀ n, P14884221078835404688.a n = (A392447 (n + 1) : ℚ)

end A392447

/-! ## A392447.P5223450995114015263

`∏{e}[(n+1)², val(#, 2)]`
-/

namespace A392447.P5223450995114015263
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation (Nat.factorization (f1 n) p) 2

end

end A392447.P5223450995114015263

namespace A392447

/-- `∏{e}[(n+1)², val(#, 2)]` -/
def P5223450995114015263.Spec : Prop :=
  ∀ n, (P5223450995114015263.a n : ℤ) = A392447 (n + 1)

end A392447

/-! ## A392447.P17484064274679836860

`A368980(A365296((n+1)²))`
-/

namespace A392447.P17484064274679836860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368980 (A365296 ((n + 1) ^ 2)).toNat

end

end A392447.P17484064274679836860

namespace A392447

/-- `A368980(A365296((n+1)²))` -/
def P17484064274679836860.Spec : Prop :=
  ∀ n, P17484064274679836860.a n = A392447 (n + 1)

end A392447

/-!
# A392448: The sum of the exponential divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

The programs for A392448, there is no canonical definition to state claims against.
-/

/-! ## A392448.P17017480617626113862

`A051377(A365296(1+n))`
-/

namespace A392448.P17017480617626113862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051377 (A365296 (1 + n)).toNat

end

end A392448.P17017480617626113862

/-! ## A392448.P6905438145248998915

`gcd(A051377(n+1), A099307(A072861(2*(n+1))))`
-/

namespace A392448.P6905438145248998915
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051377 (n + 1)) (A099307 (A072861 (2 * (n + 1))).toNat)

end

end A392448.P6905438145248998915

/-! ## A392448.P775120901311615561

`A051377(n+1)%A271269(A399965(n+3))`
-/

namespace A392448.P775120901311615561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051377 (n + 1)) (A271269 (A399965 (n + 3)).toNat)

end

end A392448.P775120901311615561

/-! ## A392448.P8798732166738343884

`gcd(A051377(n+1), A107762(n+1))`
-/

namespace A392448.P8798732166738343884
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051377 (n + 1)) (A107762 (n + 1))

end

end A392448.P8798732166738343884

/-! ## A392448.P12191014022412325996

`A051377(n+1)%A005064(A157726(n))`
-/

namespace A392448.P12191014022412325996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A051377 (n + 1)) (A005064 (A157726 n).toNat)

end

end A392448.P12191014022412325996

/-!
# A392449: The number of exponential unitary (or e-unitary) divisors of n that are squares.

The programs for A392449, the canonical program `A392449.P4738503714353542258` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392449 has offset 1).

The definition of A392449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392449.P7723293904149073750

`∏{e}[n+1, A380833(#)]`
-/

namespace A392449.P7723293904149073750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A380833 (Nat.factorization (f1 n) p)

end

end A392449.P7723293904149073750

namespace A392449

/-- `∏{e}[n+1, A380833(#)]` -/
def P7723293904149073750.Spec : Prop :=
  ∀ n, P7723293904149073750.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P11719884336601954871

`∏{p}[∏{e}[n+1, #+1], A343862(#)]`
-/

namespace A392449.P11719884336601954871
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A343862 p

end

end A392449.P11719884336601954871

namespace A392449

/-- `∏{p}[∏{e}[n+1, #+1], A343862(#)]` -/
def P11719884336601954871.Spec : Prop :=
  ∀ n, P11719884336601954871.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P717268134827063534

`char[n*(n+2)]*A359411(n+1)`
-/

namespace A392449.P717268134827063534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A359411 (n + 1)

end

end A392449.P717268134827063534

namespace A392449

/-- `char[n*(n+2)]*A359411(n+1)` -/
def P717268134827063534.Spec : Prop :=
  ∀ n, P717268134827063534.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P9889610576881079861

`∏{p}[A000005(n+1), A059939(#)]`
-/

namespace A392449.P9889610576881079861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A059939 p

end

end A392449.P9889610576881079861

namespace A392449

/-- `∏{p}[A000005(n+1), A059939(#)]` -/
def P9889610576881079861.Spec : Prop :=
  ∀ n, P9889610576881079861.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P4738503714353542258

`A000007(A344616(n+1))*A367516(n+1)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A392449

/-- `A000007(A344616(n+1))*A367516(n+1)` -/
def P4738503714353542258.Spec : Prop :=
  ∀ n, P4738503714353542258.a n = A392449 (n + 1)

theorem P4738503714353542258.correct : P4738503714353542258.Spec := by
  intro n
  simp only [A392449, Nat.add_sub_cancel]

end A392449

/-! ## A392449.P1460346382864155403

`A276084(A180559(n+1)-A000005(n+1))`
-/

namespace A392449.P1460346382864155403
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276084 (A180559 (n + 1) - A000005 (n + 1)).toNat

end

end A392449.P1460346382864155403

namespace A392449

/-- `A276084(A180559(n+1)-A000005(n+1))` -/
def P1460346382864155403.Spec : Prop :=
  ∀ n, P1460346382864155403.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P18416350563924958501

`A276084(A001359(n+1)+A000005(n+1))`
-/

namespace A392449.P18416350563924958501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276084 (A001359 (n + 1) + A000005 (n + 1)).toNat

end

end A392449.P18416350563924958501

namespace A392449

/-- `A276084(A001359(n+1)+A000005(n+1))` -/
def P18416350563924958501.Spec : Prop :=
  ∀ n, P18416350563924958501.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P13745516948956537802

`A124766(A347438(n+1)^A263653(n+2))`
-/

namespace A392449.P13745516948956537802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 (SequenceMachineLib.roundAway ((A347438 (n + 1) : ℚ) ^ (A263653 (n + 2) : ℤ))).toNat

end

end A392449.P13745516948956537802

namespace A392449

/-- `A124766(A347438(n+1)^A263653(n+2))` -/
def P13745516948956537802.Spec : Prop :=
  ∀ n, P13745516948956537802.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P7303848461919583090

`∑{d}[A289508((10+A048785(n+1))²), A010051(#)]`
-/

namespace A392449.P7303848461919583090
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289508 ((10 + A048785 (n + 1)) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A010051 d

end

end A392449.P7303848461919583090

namespace A392449

/-- `∑{d}[A289508((10+A048785(n+1))²), A010051(#)]` -/
def P7303848461919583090.Spec : Prop :=
  ∀ n, P7303848461919583090.a n = A392449 (n + 1)

end A392449

/-! ## A392449.P15213115855139947966

`and(A339689(n+1), A384362(A035182(n+1)))`
-/

namespace A392449.P15213115855139947966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A339689 (n + 1)) (A384362 (A035182 (n + 1)).toNat)

end

end A392449.P15213115855139947966

namespace A392449

/-- `and(A339689(n+1), A384362(A035182(n+1)))` -/
def P15213115855139947966.Spec : Prop :=
  ∀ n, P15213115855139947966.a n = A392449 (n + 1)

end A392449

/-!
# A392450: The number of exponential unitary (or e-unitary) divisors of n that are exponentially squarefree numbers (A209061).

The programs for A392450, the canonical program `A392450.P8569133511518808190` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392450 has offset 1).

The definition of A392450 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392450.P8569133511518808190

`∏{e}[1+n, A056671(#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A392450

/-- `∏{e}[1+n, A056671(#)]` -/
def P8569133511518808190.Spec : Prop :=
  ∀ n, P8569133511518808190.a n = A392450 (n + 1)

theorem P8569133511518808190.correct : P8569133511518808190.Spec := by
  intro n
  simp only [A392450, Nat.add_sub_cancel]

end A392450

/-! ## A392450.P6044769156533732298

`gcd(8, ∏{e}[n+1, A101296(#)])`
-/

namespace A392450.P6044769156533732298
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 8 (∏ p ∈ Nat.primeFactors (f1 n), A101296 (Nat.factorization (f1 n) p))

end

end A392450.P6044769156533732298

namespace A392450

/-- `gcd(8, ∏{e}[n+1, A101296(#)])` -/
def P6044769156533732298.Spec : Prop :=
  ∀ n, (P6044769156533732298.a n : ℤ) = A392450 (n + 1)

end A392450

/-! ## A392450.P13326180310497524264

`gcd(A006012(n), A049419(n+1))`
-/

namespace A392450.P13326180310497524264
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006012 n) (A049419 (n + 1))

end

end A392450.P13326180310497524264

namespace A392450

/-- `gcd(A006012(n), A049419(n+1))` -/
def P13326180310497524264.Spec : Prop :=
  ∀ n, (P13326180310497524264.a n : ℤ) = A392450 (n + 1)

end A392450

/-! ## A392450.P12102687368727636285

`gcd(A003500(n), A049419(n+1))`
-/

namespace A392450.P12102687368727636285
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003500 n) (A049419 (n + 1))

end

end A392450.P12102687368727636285

namespace A392450

/-- `gcd(A003500(n), A049419(n+1))` -/
def P12102687368727636285.Spec : Prop :=
  ∀ n, (P12102687368727636285.a n : ℤ) = A392450 (n + 1)

end A392450

/-! ## A392450.P6728399180666107782

`gcd(A002066(n), A049419(n+1))`
-/

namespace A392450.P6728399180666107782
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002066 n) (A049419 (n + 1))

end

end A392450.P6728399180666107782

namespace A392450

/-- `gcd(A002066(n), A049419(n+1))` -/
def P6728399180666107782.Spec : Prop :=
  ∀ n, (P6728399180666107782.a n : ℤ) = A392450 (n + 1)

end A392450

/-! ## A392450.P3627752076200607198

`A329900(A049419(n+1)*A102732(n+1))`
-/

namespace A392450.P3627752076200607198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329900 (A049419 (n + 1) * A102732 (n + 1)).toNat

end

end A392450.P3627752076200607198

namespace A392450

/-- `A329900(A049419(n+1)*A102732(n+1))` -/
def P3627752076200607198.Spec : Prop :=
  ∀ n, P3627752076200607198.a n = A392450 (n + 1)

end A392450

/-! ## A392450.P2140342509421980986

`gcd(A001411(n), A049419(n+1))`
-/

namespace A392450.P2140342509421980986
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001411 n) (A049419 (n + 1))

end

end A392450.P2140342509421980986

namespace A392450

/-- `gcd(A001411(n), A049419(n+1))` -/
def P2140342509421980986.Spec : Prop :=
  ∀ n, (P2140342509421980986.a n : ℤ) = A392450 (n + 1)

end A392450

/-! ## A392450.P11862251986294402921

`A116515(A112622(n+1))`
-/

namespace A392450.P11862251986294402921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116515 (A112622 (n + 1)).toNat

end

end A392450.P11862251986294402921

namespace A392450

/-- `A116515(A112622(n+1))` -/
def P11862251986294402921.Spec : Prop :=
  ∀ n, P11862251986294402921.a n = A392450 (n + 1)

end A392450

/-! ## A392450.P4885030016495199793

`A187816(A069739(n+1))`
-/

namespace A392450.P4885030016495199793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187816 (A069739 (n + 1)).toNat

end

end A392450.P4885030016495199793

namespace A392450

/-- `A187816(A069739(n+1))` -/
def P4885030016495199793.Spec : Prop :=
  ∀ n, P4885030016495199793.a n = A392450 (n + 1)

end A392450

/-! ## A392450.P15867818060299760275

`A255559(A127707(n+1))`
-/

namespace A392450.P15867818060299760275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255559 (A127707 (n + 1)).toNat

end

end A392450.P15867818060299760275

namespace A392450

/-- `A255559(A127707(n+1))` -/
def P15867818060299760275.Spec : Prop :=
  ∀ n, P15867818060299760275.a n = A392450 (n + 1)

end A392450

/-!
# A392451: The number of infinitary divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

The programs for A392451, the canonical program `A392451.P8918691439076179572` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392451 has offset 1).

The definition of A392451 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392451.P9841586600790475161

`∏{e}[n+1, #+1-val(#!, 2)]`
-/

namespace A392451.P9841586600790475161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p + 1 : ℤ) - (SequenceMachineLib.valuation (Nat.factorial (Nat.factorization (f1 n) p)) 2 : ℤ))

end

end A392451.P9841586600790475161

namespace A392451

/-- `∏{e}[n+1, #+1-val(#!, 2)]` -/
def P9841586600790475161.Spec : Prop :=
  ∀ n, P9841586600790475161.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P6367235784241356527

`∏{e}[1+n, A105264(#)]`
-/

namespace A392451.P6367235784241356527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A105264 (Nat.factorization (f1 n) p)

end

end A392451.P6367235784241356527

namespace A392451

/-- `∏{e}[1+n, A105264(#)]` -/
def P6367235784241356527.Spec : Prop :=
  ∀ n, P6367235784241356527.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P8918691439076179572

`∏{e}[n+1, A000120(#)+1]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A392451

/-- `∏{e}[n+1, A000120(#)+1]` -/
def P8918691439076179572.Spec : Prop :=
  ∀ n, P8918691439076179572.a n = A392451 (n + 1)

theorem P8918691439076179572.correct : P8918691439076179572.Spec := by
  intro n
  simp only [A392451, Nat.add_sub_cancel]

end A392451

/-! ## A392451.P3413501272424770358

`A000005(A375240(1+n))`
-/

namespace A392451.P3413501272424770358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A375240 (1 + n)).toNat

end

end A392451.P3413501272424770358

namespace A392451

/-- `A000005(A375240(1+n))` -/
def P3413501272424770358.Spec : Prop :=
  ∀ n, P3413501272424770358.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P16288268837100723960

`∏{e}[n+1, A000005(A001316(#))]`
-/

namespace A392451.P16288268837100723960
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000005 (A001316 (Nat.factorization (f1 n) p)).toNat

end

end A392451.P16288268837100723960

namespace A392451

/-- `∏{e}[n+1, A000005(A001316(#))]` -/
def P16288268837100723960.Spec : Prop :=
  ∀ n, P16288268837100723960.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P11922679045729507794

`∏{e}[n+1, A058213(A000120(#))]`
-/

namespace A392451.P11922679045729507794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A058213 (A000120 (Nat.factorization (f1 n) p)).toNat

end

end A392451.P11922679045729507794

namespace A392451

/-- `∏{e}[n+1, A058213(A000120(#))]` -/
def P11922679045729507794.Spec : Prop :=
  ∀ n, P11922679045729507794.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P6491087416879008117

`∏{e}[(1+n)*∏{p}[1+n, #], A211100(#)]`
-/

namespace A392451.P6491087416879008117
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) * (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A211100 (Nat.factorization (f1 n) p)

end

end A392451.P6491087416879008117

namespace A392451

/-- `∏{e}[(1+n)*∏{p}[1+n, #], A211100(#)]` -/
def P6491087416879008117.Spec : Prop :=
  ∀ n, P6491087416879008117.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P1615881454882500718

`A365488(A011262(n+1))`
-/

namespace A392451.P1615881454882500718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365488 (A011262 (n + 1)).toNat

end

end A392451.P1615881454882500718

namespace A392451

/-- `A365488(A011262(n+1))` -/
def P1615881454882500718.Spec : Prop :=
  ∀ n, P1615881454882500718.a n = A392451 (n + 1)

end A392451

/-! ## A392451.P7536260426897224848

`A322483(A007913(n+1)*A019554(n+1))`
-/

namespace A392451.P7536260426897224848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322483 (A007913 (n + 1) * A019554 (n + 1)).toNat

end

end A392451.P7536260426897224848

namespace A392451

/-- `A322483(A007913(n+1)*A019554(n+1))` -/
def P7536260426897224848.Spec : Prop :=
  ∀ n, P7536260426897224848.a n = A392451 (n + 1)

end A392451

/-!
# A392452: The number of coreful infinitary divisors of n that are numbers whose prime factorization exponents are all powers of 2 (A138302).

The programs for A392452, the canonical program `A392452.P10509127174743125491` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392452 has offset 1).

The definition of A392452 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A392452.P10509127174743125491

`∏{e}[n+1, #-val(#!, 2)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392452

/-- `∏{e}[n+1, #-val(#!, 2)]` -/
def P10509127174743125491.Spec : Prop :=
  ∀ n, P10509127174743125491.a n = A392452 (n + 1)

theorem P10509127174743125491.correct : P10509127174743125491.Spec := by
  intro n
  simp only [A392452, Nat.add_sub_cancel]

end A392452

/-! ## A392452.P7808331835263311900

`∏{e}[1+n, A000120(#)]`
-/

namespace A392452.P7808331835263311900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A000120 (Nat.factorization (f1 n) p)

end

end A392452.P7808331835263311900

namespace A392452

/-- `∏{e}[1+n, A000120(#)]` -/
def P7808331835263311900.Spec : Prop :=
  ∀ n, P7808331835263311900.a n = A392452 (n + 1)

end A392452

/-! ## A392452.P9317843138181507371

`∏{e}[A375240(n+1), #]`
-/

namespace A392452.P9317843138181507371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375240 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A392452.P9317843138181507371

namespace A392452

/-- `∏{e}[A375240(n+1), #]` -/
def P9317843138181507371.Spec : Prop :=
  ∀ n, (P9317843138181507371.a n : ℤ) = A392452 (n + 1)

end A392452

/-! ## A392452.P1485670323120271587

`A046155(1+A363329(1+n))`
-/

namespace A392452.P1485670323120271587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046155 (1 + A363329 (1 + n)).toNat

end

end A392452.P1485670323120271587

namespace A392452

/-- `A046155(1+A363329(1+n))` -/
def P1485670323120271587.Spec : Prop :=
  ∀ n, P1485670323120271587.a n = A392452 (n + 1)

end A392452

/-! ## A392452.P17498911038150020235

`∏{e}[(n+1)²/∏{p}[n+1, #], A124767(#)]`
-/

namespace A392452.P17498911038150020235
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, A124767 (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p)

end

end A392452.P17498911038150020235

namespace A392452

/-- `∏{e}[(n+1)²/∏{p}[n+1, #], A124767(#)]` -/
def P17498911038150020235.Spec : Prop :=
  ∀ n, P17498911038150020235.a n = A392452 (n + 1)

end A392452

/-! ## A392452.P5642798517167862086

`A276086(A382290(n+1)^A254938(2*n+5))`
-/

namespace A392452.P5642798517167862086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (SequenceMachineLib.roundAway ((A382290 (n + 1) : ℚ) ^ (A254938 (2 * n + 5) : ℤ))).toNat

end

end A392452.P5642798517167862086

namespace A392452

/-- `A276086(A382290(n+1)^A254938(2*n+5))` -/
def P5642798517167862086.Spec : Prop :=
  ∀ n, P5642798517167862086.a n = A392452 (n + 1)

end A392452

/-! ## A392452.P626260852510093457

`A064547(2^A366763(n+1))`
-/

namespace A392452.P626260852510093457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064547 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A366763 (n + 1) : ℤ))).toNat

end

end A392452.P626260852510093457

namespace A392452

/-- `A064547(2^A366763(n+1))` -/
def P626260852510093457.Spec : Prop :=
  ∀ n, P626260852510093457.a n = A392452 (n + 1)

end A392452

/-!
# A392454: a(n) = Sum_{k=0..floor(2*n/3)} binomial(2*k+1,2*n-3*k).

The programs for A392454, the canonical program `A392454.P12091994583889596618` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392454 has offset 0).

The definition of A392454 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/3), C(2*#+1, 2*n-3*#)]` (program `A392454.P12091994583889596618`, by `A392454.P12091994583889596618.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392454.P18444600216601421636

`ogf((1-x^2+x^3)/(1-4x^2-x^3+2x^4-x^5))`
-/

namespace A392454.P18444600216601421636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1, 1] [1, 0, -4, -1, 2, -1] n

end

end A392454.P18444600216601421636

namespace A392454

/-- `ogf((1-x^2+x^3)/(1-4x^2-x^3+2x^4-x^5))` -/
def P18444600216601421636.Spec : Prop :=
  ∀ n, P18444600216601421636.a n = A392454 n

end A392454

/-! ## A392454.P8393862469342533652

`4*a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=3, a(3)=2, a(4)=10`
-/

namespace A392454.P8393862469342533652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 3, 2, 10] fun n a =>
  4 * a (n - 2) + a (n - 3) - 2 * a (n - 4) + a (n - 5)

end

end A392454.P8393862469342533652

namespace A392454

/-- `4*a(n-2)+a(n-3)-2*a(n-4)+a(n-5)` -/
def P8393862469342533652.Spec : Prop :=
  ∀ n, P8393862469342533652.a n = A392454 n

end A392454

/-! ## A392454.P12091994583889596618

`∑{#}[floor(2*n/3), C(2*#+1, 2*n-3*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392454

/-- `∑{#}[floor(2*n/3), C(2*#+1, 2*n-3*#)]` -/
def P12091994583889596618.Spec : Prop :=
  ∀ n, (P12091994583889596618.a n : ℤ) = A392454 n

theorem P12091994583889596618.correct : P12091994583889596618.Spec := by
  intro n
  simp only [A392454]

end A392454

/-! ## A392454.P11565450205029274390

`A052920(record[xor(3, n)])`
-/

namespace A392454.P11565450205029274390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052920 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A392454.P11565450205029274390

namespace A392454

/-- `A052920(record[xor(3, n)])` -/
def P11565450205029274390.Spec : Prop :=
  ∀ n, P11565450205029274390.a n = A392454 n

end A392454

/-! ## A392454.P7337399133907047459

`A392428(n+2)-A391600(n)`
-/

namespace A392454.P7337399133907047459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392428 (n + 2) - A391600 n

end

end A392454.P7337399133907047459

namespace A392454

/-- `A392428(n+2)-A391600(n)` -/
def P7337399133907047459.Spec : Prop :=
  ∀ n, P7337399133907047459.a n = A392454 n

end A392454

/-!
# A392455: a(n) = Sum_{k=0..floor(2*n/5)} binomial(2*k+1,2*n-5*k).

The programs for A392455, the canonical program `A392455.P11839935185542378380` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392455 has offset 0).

The definition of A392455 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/5), C(2*#+1, 2*n-5*#)]` (program `A392455.P11839935185542378380`, by `A392455.P11839935185542378380.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392455.P1706311959197500763

`ogf((1-x^3+x^4)/(1-4x^3-x^5+2x^6-x^7))`
-/

namespace A392455.P1706311959197500763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1, 1] [1, 0, 0, -4, 0, -1, 2, -1] n

end

end A392455.P1706311959197500763

namespace A392455

/-- `ogf((1-x^3+x^4)/(1-4x^3-x^5+2x^6-x^7))` -/
def P1706311959197500763.Spec : Prop :=
  ∀ n, P1706311959197500763.a n = A392455 n

end A392455

/-! ## A392455.P13570136347101353320

`4*a(n-3)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=3, a(4)=1, a(5)=1, a(6)=10`
-/

namespace A392455.P13570136347101353320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 3, 1, 1, 10] fun n a =>
  4 * a (n - 3) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A392455.P13570136347101353320

namespace A392455

/-- `4*a(n-3)+a(n-5)-2*a(n-6)+a(n-7)` -/
def P13570136347101353320.Spec : Prop :=
  ∀ n, P13570136347101353320.a n = A392455 n

end A392455

/-! ## A392455.P11839935185542378380

`∑{#}[floor(2*n/5), C(2*#+1, 2*n-5*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392455

/-- `∑{#}[floor(2*n/5), C(2*#+1, 2*n-5*#)]` -/
def P11839935185542378380.Spec : Prop :=
  ∀ n, (P11839935185542378380.a n : ℤ) = A392455 n

theorem P11839935185542378380.correct : P11839935185542378380.Spec := by
  intro n
  simp only [A392455]

end A392455

/-! ## A392455.P17560674643242458813

`A369816(4*n+5)`
-/

namespace A392455.P17560674643242458813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369816 (4 * n + 5)

end

end A392455.P17560674643242458813

namespace A392455

/-- `A369816(4*n+5)` -/
def P17560674643242458813.Spec : Prop :=
  ∀ n, P17560674643242458813.a n = A392455 n

end A392455

/-! ## A392455.P15799053451724038178

`A392429(n+3)-A392487(n)`
-/

namespace A392455.P15799053451724038178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392429 (n + 3) - A392487 n

end

end A392455.P15799053451724038178

namespace A392455

/-- `A392429(n+3)-A392487(n)` -/
def P15799053451724038178.Spec : Prop :=
  ∀ n, P15799053451724038178.a n = A392455 n

end A392455

/-!
# A392456: a(n) = Sum_{k=0..floor(2*n/7)} binomial(2*k+1,2*n-7*k).

The programs for A392456, the canonical program `A392456.P4892170984643066651` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392456 has offset 0).

The definition of A392456 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(2*n/7), C(2*#+1, 2*n-7*#)]` (program `A392456.P4892170984643066651`, by `A392456.P4892170984643066651.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392456.P12851857564400953604

`4*a(n-4)+a(n-7)-2*a(n-8)+a(n-9)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=3, a(5)=1, a(6)=0, a(7)=1, a(8)=10`
-/

namespace A392456.P12851857564400953604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 3, 1, 0, 1, 10] fun n a =>
  4 * a (n - 4) + a (n - 7) - 2 * a (n - 8) + a (n - 9)

end

end A392456.P12851857564400953604

namespace A392456

/-- `4*a(n-4)+a(n-7)-2*a(n-8)+a(n-9)` -/
def P12851857564400953604.Spec : Prop :=
  ∀ n, P12851857564400953604.a n = A392456 n

end A392456

/-! ## A392456.P10779701123055928980

`ogf((1-x^4+x^5)/(1-4x^4-x^7+2x^8-x^9))`
-/

namespace A392456.P10779701123055928980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 0, -1, 1] [1, 0, 0, 0, -4, 0, 0, -1, 2, -1] n

end

end A392456.P10779701123055928980

namespace A392456

/-- `ogf((1-x^4+x^5)/(1-4x^4-x^7+2x^8-x^9))` -/
def P10779701123055928980.Spec : Prop :=
  ∀ n, P10779701123055928980.a n = A392456 n

end A392456

/-! ## A392456.P4892170984643066651

`∑{#}[floor(2*n/7), C(2*#+1, 2*n-7*#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392456

/-- `∑{#}[floor(2*n/7), C(2*#+1, 2*n-7*#)]` -/
def P4892170984643066651.Spec : Prop :=
  ∀ n, (P4892170984643066651.a n : ℤ) = A392456 n

theorem P4892170984643066651.correct : P4892170984643066651.Spec := by
  intro n
  simp only [A392456]

end A392456

/-!
# A392459: Numbers that cannot be expressed as the sum of the partial products of some sequence of primes.

The programs for A392459, there is no canonical definition to state claims against.
-/

/-! ## A392459.P12324213057147473645

`A180337(n+1)-1`
-/

namespace A392459.P12324213057147473645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180337 (n + 1) - 1

end

end A392459.P12324213057147473645

/-! ## A392459.P14275685896633002173

`eq[0, A317240(n+1)]`
-/

namespace A392459.P14275685896633002173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317240 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A392459.P14275685896633002173

/-! ## A392459.P5740484271822665329

`A023443(A180337(n+1))`
-/

namespace A392459.P5740484271822665329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A180337 (n + 1)).toNat

end

end A392459.P5740484271822665329

/-! ## A392459.P191805905313924612

`A023444(A180337(n+1)+1)`
-/

namespace A392459.P191805905313924612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A180337 (n + 1) + 1).toNat

end

end A392459.P191805905313924612

/-! ## A392459.P10015215729292806378

`A209635(A347816(n+1))+A180337(n+1)`
-/

namespace A392459.P10015215729292806378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209635 (A347816 (n + 1)).toNat + A180337 (n + 1)

end

end A392459.P10015215729292806378

/-!
# A392460: Number of transitive relations on an n-set with exactly seven ordered pairs.

The programs for A392460, there is no canonical definition to state claims against.
-/

/-! ## A392460.P2795914337201259795

`A395093(n)-A394769(n)`
-/

namespace A392460.P2795914337201259795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395093 n - A394769 n

end

end A392460.P2795914337201259795

/-!
# A392461: a(n) is the minimum diameter of a n-element set of integers for which no nonzero d has more than 2 representations as a difference of elements of the set.

The programs for A392461, there is no canonical definition to state claims against.
-/

/-! ## A392461.P6176355283811799935

`∑[∑[A131735(∑[n*(8*n+3)])]]`
-/

namespace A392461.P6176355283811799935
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (8 * n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131735 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392461.P6176355283811799935

/-! ## A392461.P10458185759537843272

`∑[∑[A079978(A228540(n))]]`
-/

namespace A392461.P10458185759537843272
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A228540 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392461.P10458185759537843272

/-! ## A392461.P17641203833493569100

`∑[∑[A053867(A277934(n))]]`
-/

namespace A392461.P17641203833493569100
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053867 (A277934 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392461.P17641203833493569100

/-! ## A392461.P12144704836334028080

`∑[∑[A092436(A274473(n))]]`
-/

namespace A392461.P12144704836334028080
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092436 (A274473 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392461.P12144704836334028080

/-! ## A392461.P11945144370210742201

`∑[∑[A123110(A398480(n))]]`
-/

namespace A392461.P11945144370210742201
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123110 (A398480 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A392461.P11945144370210742201

/-!
# A392462: a(n) is the minimum diameter of a n-element set of integers for which no nonzero d has more than 3 representations as a difference of elements of the set.

The programs for A392462, there is no canonical definition to state claims against.
-/

/-! ## A392462.P3610735086866115915

`floor(∑[floor(A243498(n+1)/2)]/2)`
-/

namespace A392462.P3610735086866115915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A243498 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌋

end

end A392462.P3610735086866115915

/-! ## A392462.P13185838613390365271

`A057367(∑[∑[A086247(n+1)]])`
-/

namespace A392462.P13185838613390365271
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086247 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057367 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A392462.P13185838613390365271

/-! ## A392462.P10304223762351605682

`A135665(A314522(n)+A002128(n+6))`
-/

namespace A392462.P10304223762351605682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (A314522 n + A002128 (n + 6)).toNat

end

end A392462.P10304223762351605682

/-! ## A392462.P12852929836083318904

`floor((∑[n]*A158411(2^(n+1))+6)/9)`
-/

namespace A392462.P12852929836083318904
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A158411 (2 ^ (n + 1)) + 6 : ℚ) / 9⌋

end

end A392462.P12852929836083318904

/-!
# A392463: a(n) is the minimum diameter of a n-element set of integers for which no nonzero d has more than 4 representations as a difference of elements of the set.

The programs for A392463, there is no canonical definition to state claims against.
-/

/-! ## A392463.P5082913011879668805

`round(∑[∑[A115580(2*n+1)]]/4)`
-/

namespace A392463.P5082913011879668805
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115580 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4)

end

end A392463.P5082913011879668805

/-! ## A392463.P18367214769999261604

`ceil(A131117(n+1)/A000217(n+3)+∑[n/3])`
-/

namespace A392463.P18367214769999261604
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A131117 (n + 1) : ℚ) / (A000217 (n + 3) : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A392463.P18367214769999261604

/-! ## A392463.P11977739732261411808

`ceil((A372815(n+1)-A352823(A139099(n+2)))/6)`
-/

namespace A392463.P11977739732261411808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A372815 (n + 1) - A352823 (A139099 (n + 2)).toNat : ℚ) / 6⌉

end

end A392463.P11977739732261411808

/-! ## A392463.P5214898884649309352

`A090532(A336866(n+2)+A063834(n))`
-/

namespace A392463.P5214898884649309352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090532 (A336866 (n + 2) + A063834 n).toNat

end

end A392463.P5214898884649309352

/-!
# A392465: Sum of decimal digits of A101686.

The programs for A392465, there is no canonical definition to state claims against.
-/

/-! ## A392465.P1791723500034456451

`∑{digits}[∏[fp[sqrt(n)]], #]`
-/

namespace A392465.P1791723500034456451
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A392465.P1791723500034456451

/-! ## A392465.P10188500904702471745

`∑{digits}[∏[n²+1], #]`
-/

namespace A392465.P10188500904702471745
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A392465.P10188500904702471745

/-! ## A392465.P13018362527752531681

`∑{digits}[A101686(n)+1, #]-1`
-/

namespace A392465.P13018362527752531681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101686 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ) - 1

end

end A392465.P13018362527752531681

/-! ## A392465.P5390310669156630202

`log2(∏{digits}[∏[n²+1], 2^#])`
-/

namespace A392465.P5390310669156630202
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod : ℕ) : ℝ)

end

end A392465.P5390310669156630202

/-!
# A392466: a(1) = 1; for n > 1, a(n) = (n-1)*(n-2)^(A000120(n-1) - 1).

The programs for A392466, there is no canonical definition to state claims against.
-/

/-! ## A392466.P4869029842546452192

`A255740(C(n+1+n+1-1, 2)+n+1)`
-/

namespace A392466.P4869029842546452192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255740 (Nat.choose ((n + 1 + (n + 1) : ℤ) - 1).toNat 2 + (n + 1))

end

end A392466.P4869029842546452192

/-! ## A392466.P9105028738714066724

`A255740((1+n)²+n²)`
-/

namespace A392466.P9105028738714066724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255740 ((1 + n) ^ 2 + n ^ 2)

end

end A392466.P9105028738714066724

/-! ## A392466.P13230943264133473672

`A158497(∑[n]+A000120(n))`
-/

namespace A392466.P13230943264133473672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158497 (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + A000120 n).toNat

end

end A392466.P13230943264133473672

/-! ## A392466.P14574200415123132304

`filter[A171698(2*n), A155898(#)]`
-/

namespace A392466.P14574200415123132304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171698 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A155898 (f1 j).toNat = 1) n)

end

end A392466.P14574200415123132304

/-!
# A392467: Numbers whose sum of odd indexed divisors divides the sum of its divisors.

The programs for A392467, there is no canonical definition to state claims against.
-/

/-! ## A392467.P14384978995123344138

`lt[A267349(2*(n+2)), A374997(3*n+2)]+1`
-/

namespace A392467.P14384978995123344138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267349 (2 * (n + 2))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374997 (3 * n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A392467.P14384978995123344138

/-! ## A392467.P12826875383032072478

`lt[A385001(n), A133299(3*n+1)]`
-/

namespace A392467.P12826875383032072478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385001 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133299 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392467.P12826875383032072478

/-! ## A392467.P15388018502975866621

`comp[A048793(3*n)*(A202179(n+2)+1)²]`
-/

namespace A392467.P15388018502975866621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048793 (3 * n) * (A202179 (n + 2) + 1) ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A392467.P15388018502975866621

/-! ## A392467.P14293715574061962209

`lt[(A177243(n+1)+A008479(n+1))%2, 1]+1`
-/

namespace A392467.P14293715574061962209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A177243 (n + 1) + A008479 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A392467.P14293715574061962209

/-! ## A392467.P7508822795479278379

`lt[A095342(A278949(n)), A118429(n)]`
-/

namespace A392467.P7508822795479278379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095342 (A278949 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118429 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392467.P7508822795479278379

/-!
# A392468: G.f. A(x) satisfies: A(x) = 1 + x * A(x/(1 - 2*x)^2) / (1 - 2*x).

The programs for A392468, there is no canonical definition to state claims against.
-/

/-! ## A392468.P4561077641767875145

`Δ[A029578(∑[A159311(n)])]`
-/

namespace A392468.P4561077641767875145
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159311 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392468.P4561077641767875145

/-! ## A392468.P16158170888012774027

`2*(A229301(A074059(n+1))-1)+1`
-/

namespace A392468.P16158170888012774027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A229301 (A074059 (n + 1)).toNat - 1) + 1

end

end A392468.P16158170888012774027

/-!
# A392471: Triangle read by rows: T(n,k) is the number of nested cycle partitions of n labeled nodes into k components.

The programs for A392471, there is no canonical definition to state claims against.
-/

/-! ## A392471.P13123619945799258304

`A318407(A360205(n))`
-/

namespace A392471.P13123619945799258304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318407 (A360205 n).toNat

end

end A392471.P13123619945799258304

/-! ## A392471.P7942084466937873510

`A116511(A266183(n+2))`
-/

namespace A392471.P7942084466937873510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116511 (A266183 (n + 2)).toNat

end

end A392471.P7942084466937873510

/-!
# A392473: a(0) = 0, a(1) = 1; otherwise, a(n) = a(n-1) + a(m), where m is the greatest square < n.

The programs for A392473, the canonical program `A392473.P4934109314884397624` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392473 has offset 0).

The definition of A392473 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392473.P4934109314884397624

`a(n-1)+a(floor(sqrt(n-1))²)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392473

/-- `a(n-1)+a(floor(sqrt(n-1))²)` -/
def P4934109314884397624.Spec : Prop :=
  ∀ n, (P4934109314884397624.a n : ℤ) = A392473 n

theorem P4934109314884397624.correct : P4934109314884397624.Spec := by
  intro n
  simp only [A392473]

end A392473

/-! ## A392473.P2229908036887515900

`lt[A022830(A368577(n)), A040052(n)]`
-/

namespace A392473.P2229908036887515900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022830 (A368577 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040052 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A392473.P2229908036887515900

namespace A392473

/-- `lt[A022830(A368577(n)), A040052(n)]` -/
def P2229908036887515900.Spec : Prop :=
  ∀ n, (P2229908036887515900.a n : ℤ) = A392473 n

end A392473

/-! ## A392473.P15116169904366095898

`record[(A296131(n+1)*A284559(A057064(n+2)))%(n+1)]`
-/

namespace A392473.P15116169904366095898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296131 (n + 1) * A284559 (A057064 (n + 2)).toNat) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392473.P15116169904366095898

namespace A392473

/-- `record[(A296131(n+1)*A284559(A057064(n+2)))%(n+1)]` -/
def P15116169904366095898.Spec : Prop :=
  ∀ n, P15116169904366095898.a n = A392473 n

end A392473

/-!
# A392477: A modified Sisyphus function: a(n) = concatenation of (number of odd digits in n) (number of even digits in n) (number of digits in n).

The programs for A392477, there is no canonical definition to state claims against.
-/

/-! ## A392477.P1314806499982420706

`A004086(A171797(n))`
-/

namespace A392477.P1314806499982420706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004086 (A171797 n).toNat

end

end A392477.P1314806499982420706

/-! ## A392477.P6942436716205438792

`A345110(A392220(n))`
-/

namespace A392477.P6942436716205438792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345110 (A392220 n).toNat

end

end A392477.P6942436716205438792

/-! ## A392477.P1714695917675729461

`A032762(A392220(n)+1)`
-/

namespace A392477.P1714695917675729461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032762 (A392220 n + 1).toNat

end

end A392477.P1714695917675729461

/-! ## A392477.P5327514529567556836

`A073053(A167677(A065031(n)))`
-/

namespace A392477.P5327514529567556836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073053 (A167677 (A065031 n).toNat).toNat

end

end A392477.P5327514529567556836

/-! ## A392477.P12693085878279109540

`A308106(gcd((n+1)^3+n+1, n%10))`
-/

namespace A392477.P12693085878279109540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308106 (Nat.gcd ((n + 1) ^ 3 + (n + 1)) (n % 10))

end

end A392477.P12693085878279109540

/-!
# A392478: Number of dominating sets in the n-necklace graph.

The programs for A392478, the canonical program `A392478.P6871897596749963138` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392478 has offset 0).

The definition of A392478 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A392478.P2312903141209266885

`ogf((3-30x+13x^2)/(1-15x+13x^2-3x^3))`
-/

namespace A392478.P2312903141209266885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -30, 13] [1, -15, 13, -3] n

end

end A392478.P2312903141209266885

namespace A392478

/-- `ogf((3-30x+13x^2)/(1-15x+13x^2-3x^3))` -/
def P2312903141209266885.Spec : Prop :=
  ∀ n, P2312903141209266885.a n = A392478 n

/-- Found by the tactic `generating_function`. -/
theorem P2312903141209266885.correct : P2312903141209266885.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A392478, Nat.add_sub_cancel, A392478.P2312903141209266885.a, A392478.P6871897596749963138.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A392478

/-! ## A392478.P6871897596749963138

`15*a(n-1)-13*a(n-2)+3*a(n-3)` with `a(0)=3, a(1)=15, a(2)=199`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392478

/-- `15*a(n-1)-13*a(n-2)+3*a(n-3)` -/
def P6871897596749963138.Spec : Prop :=
  ∀ n, P6871897596749963138.a n = A392478 n

theorem P6871897596749963138.correct : P6871897596749963138.Spec := by
  intro n
  simp only [A392478]

end A392478

/-!
# A392480: Squares with non-distinct digits.

The programs for A392480, there is no canonical definition to state claims against.
-/

/-! ## A392480.P5604751530229500889

`(comp[A119509(n+1)-1]+1)²`
-/

namespace A392480.P5604751530229500889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119509 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) ^ 2

end

end A392480.P5604751530229500889

/-! ## A392480.P16038660426823484148

`∩[A109303(n+1), n²]`
-/

namespace A392480.P16038660426823484148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109303 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A392480.P16038660426823484148

/-! ## A392480.P6251871330433293779

`∩[A000290(n), A109303(n+1)]`
-/

namespace A392480.P6251871330433293779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392480.P6251871330433293779

/-! ## A392480.P1473076132534565965

`∩[A034793(n+1), A109303(n+1)]`
-/

namespace A392480.P1473076132534565965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034793 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392480.P1473076132534565965

/-! ## A392480.P18371305028395222181

`∩[A085960(n+1), A109303(n+1)]`
-/

namespace A392480.P18371305028395222181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085960 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392480.P18371305028395222181

/-!
# A392481: Numbers k such that both (3*k-3)^2 + k^2 and (3*k)^2 + (k+1)^2 are prime.

The programs for A392481, there is no canonical definition to state claims against.
-/

/-! ## A392481.P3232308620133295380

`A141497(A001358(n+1)-A375706(n+1))`
-/

namespace A392481.P3232308620133295380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141497 (A001358 (n + 1) - A375706 (n + 1)).toNat

end

end A392481.P3232308620133295380

/-!
# A392485: Number of n X n Boolean matrices that are row-consistent but not column-consistent.

The programs for A392485, there is no canonical definition to state claims against.
-/

/-! ## A392485.P12840310419182318328

`A055601(n+1)-A048291(n+1)`
-/

namespace A392485.P12840310419182318328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055601 (n + 1) - A048291 (n + 1)

end

end A392485.P12840310419182318328

/-! ## A392485.P15881831443574237264

`A287065(n+1)%A048291(n+1)/2`
-/

namespace A392485.P15881831443574237264
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.tmod (A287065 (n + 1)) (A048291 (n + 1)) : ℚ) / 2

end

end A392485.P15881831443574237264

/-! ## A392485.P10036133779328282548

`A116506(n+1)-A116507(n+1)`
-/

namespace A392485.P10036133779328282548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116506 (n + 1) - A116507 (n + 1)

end

end A392485.P10036133779328282548

/-!
# A392486: Number of n X n Boolean matrices having at least one zero row and at least one zero column.

The programs for A392486, there is no canonical definition to state claims against.
-/

/-! ## A392486.P6831261317853093832

`A002416(n+1)-A287065(n+1)`
-/

namespace A392486.P6831261317853093832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002416 (n + 1) - A287065 (n + 1)

end

end A392486.P6831261317853093832

/-! ## A392486.P13980570495326814708

`A005333(n+1)+A377649(n+1)-A287065(n+1)`
-/

namespace A392486.P13980570495326814708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005333 (n + 1) + (A377649 (n + 1) - A287065 (n + 1))

end

end A392486.P13980570495326814708

/-!
# A392487: a(n) = Sum_{k=0..floor((2*n+1)/5)} binomial(2*k+1,2*n-5*k+1).

The programs for A392487, the canonical program `A392487.P8485794666572510329` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392487 has offset 0).

The definition of A392487 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor((2*n+1)/5), C(2*#+1, 2*n-5*#+1)]` (program `A392487.P8485794666572510329`, by `A392487.P8485794666572510329.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392487.P7955142106458207248

`4*a(n-3)+a(n-5)-2*a(n-6)+a(n-7)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=3, a(4)=0, a(5)=5, a(6)=10`
-/

namespace A392487.P7955142106458207248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 3, 0, 5, 10] fun n a =>
  4 * a (n - 3) + a (n - 5) - 2 * a (n - 6) + a (n - 7)

end

end A392487.P7955142106458207248

namespace A392487

/-- `4*a(n-3)+a(n-5)-2*a(n-6)+a(n-7)` -/
def P7955142106458207248.Spec : Prop :=
  ∀ n, P7955142106458207248.a n = A392487 n

end A392487

/-! ## A392487.P9011054343613739200

`ogf((1+x^2-x^3)/(1-4x^3-x^5+2x^6-x^7))`
-/

namespace A392487.P9011054343613739200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 1, -1] [1, 0, 0, -4, 0, -1, 2, -1] n

end

end A392487.P9011054343613739200

namespace A392487

/-- `ogf((1+x^2-x^3)/(1-4x^3-x^5+2x^6-x^7))` -/
def P9011054343613739200.Spec : Prop :=
  ∀ n, P9011054343613739200.a n = A392487 n

end A392487

/-! ## A392487.P8485794666572510329

`∑{#}[floor((2*n+1)/5), C(2*#+1, 2*n-5*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392487

/-- `∑{#}[floor((2*n+1)/5), C(2*#+1, 2*n-5*#+1)]` -/
def P8485794666572510329.Spec : Prop :=
  ∀ n, (P8485794666572510329.a n : ℤ) = A392487 n

theorem P8485794666572510329.correct : P8485794666572510329.Spec := by
  intro n
  simp only [A392487]

end A392487

/-! ## A392487.P10113061077945749132

`A369816(A004767(n+1))`
-/

namespace A392487.P10113061077945749132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369816 (A004767 (n + 1)).toNat

end

end A392487.P10113061077945749132

namespace A392487

/-- `A369816(A004767(n+1))` -/
def P10113061077945749132.Spec : Prop :=
  ∀ n, P10113061077945749132.a n = A392487 n

end A392487

/-! ## A392487.P2292881767639722239

`A392455(n+1)+A392429(n)-A392429(n+1)`
-/

namespace A392487.P2292881767639722239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392455 (n + 1) + (A392429 n - A392429 (n + 1))

end

end A392487.P2292881767639722239

namespace A392487

/-- `A392455(n+1)+A392429(n)-A392429(n+1)` -/
def P2292881767639722239.Spec : Prop :=
  ∀ n, P2292881767639722239.a n = A392487 n

end A392487

/-!
# A392488: a(n) = Sum_{k=0..floor((2*n+1)/7)} binomial(2*k+1,2*n-7*k+1).

The programs for A392488, the canonical program `A392488.P9623212066053453678` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392488 has offset 0).

The definition of A392488 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor((2*n+1)/7), C(2*#+1, 2*n-7*#+1)]` (program `A392488.P9623212066053453678`, by `A392488.P9623212066053453678.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392488.P14323190195778832669

`4*a(n-4)+a(n-7)-2*a(n-8)+a(n-9)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=1, a(4)=3, a(5)=0, a(6)=0, a(7)=5, a(8)=10`
-/

namespace A392488.P14323190195778832669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 1, 3, 0, 0, 5, 10] fun n a =>
  4 * a (n - 4) + a (n - 7) - 2 * a (n - 8) + a (n - 9)

end

end A392488.P14323190195778832669

namespace A392488

/-- `4*a(n-4)+a(n-7)-2*a(n-8)+a(n-9)` -/
def P14323190195778832669.Spec : Prop :=
  ∀ n, P14323190195778832669.a n = A392488 n

end A392488

/-! ## A392488.P461148289954653104

`ogf((1+x^3-x^4)/(1-4x^4-x^7+2x^8-x^9))`
-/

namespace A392488.P461148289954653104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, 1, -1] [1, 0, 0, 0, -4, 0, 0, -1, 2, -1] n

end

end A392488.P461148289954653104

namespace A392488

/-- `ogf((1+x^3-x^4)/(1-4x^4-x^7+2x^8-x^9))` -/
def P461148289954653104.Spec : Prop :=
  ∀ n, P461148289954653104.a n = A392488 n

end A392488

/-! ## A392488.P9623212066053453678

`∑{#}[floor((2*n+1)/7), C(2*#+1, 2*n-7*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392488

/-- `∑{#}[floor((2*n+1)/7), C(2*#+1, 2*n-7*#+1)]` -/
def P9623212066053453678.Spec : Prop :=
  ∀ n, (P9623212066053453678.a n : ℤ) = A392488 n

theorem P9623212066053453678.correct : P9623212066053453678.Spec := by
  intro n
  simp only [A392488]

end A392488

/-! ## A392488.P3863657960792471238

`A392456(n+1)+A392430(n)-A392430(n+1)`
-/

namespace A392488.P3863657960792471238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392456 (n + 1) + (A392430 n - A392430 (n + 1))

end

end A392488.P3863657960792471238

namespace A392488

/-- `A392456(n+1)+A392430(n)-A392430(n+1)` -/
def P3863657960792471238.Spec : Prop :=
  ∀ n, P3863657960792471238.a n = A392488 n

end A392488

/-!
# A392489: a(n) = Sum_{k=0..floor(n/2)} binomial(k+1,2*n-4*k+1).

The programs for A392489, the canonical program `A392489.P7666808766248068551` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392489 has offset 0).

The definition of A392489 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/2), C(#+1, 2*n-4*#+1)]` (program `A392489.P7666808766248068551`, by `A392489.P7666808766248068551.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392489.P2567396300237426059

`ogf(1/(1-2x^2+x^4-x^5))`
-/

namespace A392489.P2567396300237426059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, -2, 0, 1, -1] n

end

end A392489.P2567396300237426059

namespace A392489

/-- `ogf(1/(1-2x^2+x^4-x^5))` -/
def P2567396300237426059.Spec : Prop :=
  ∀ n, P2567396300237426059.a n = A392489 n

end A392489

/-! ## A392489.P15509680287055895193

`2*a(n-2)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=2, a(3)=0, a(4)=3`
-/

namespace A392489.P15509680287055895193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 0, 3] fun n a =>
  2 * a (n - 2) - a (n - 4) + a (n - 5)

end

end A392489.P15509680287055895193

namespace A392489

/-- `2*a(n-2)-a(n-4)+a(n-5)` -/
def P15509680287055895193.Spec : Prop :=
  ∀ n, P15509680287055895193.a n = A392489 n

end A392489

/-! ## A392489.P7666808766248068551

`∑{#}[floor(n/2), C(#+1, 2*n-4*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392489

/-- `∑{#}[floor(n/2), C(#+1, 2*n-4*#+1)]` -/
def P7666808766248068551.Spec : Prop :=
  ∀ n, (P7666808766248068551.a n : ℤ) = A392489 n

theorem P7666808766248068551.correct : P7666808766248068551.Spec := by
  intro n
  simp only [A392489]

end A392489

/-! ## A392489.P14636491480882394425

`A017827(2*n+5)`
-/

namespace A392489.P14636491480882394425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017827 (2 * n + 5)

end

end A392489.P14636491480882394425

namespace A392489

/-- `A017827(2*n+5)` -/
def P14636491480882394425.Spec : Prop :=
  ∀ n, P14636491480882394425.a n = A392489 n

end A392489

/-! ## A392489.P14700120399153972836

`Δ[A103372(2*n+5)]`
-/

namespace A392489.P14700120399153972836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103372 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392489.P14700120399153972836

namespace A392489

/-- `Δ[A103372(2*n+5)]` -/
def P14700120399153972836.Spec : Prop :=
  ∀ n, P14700120399153972836.a n = A392489 n

end A392489

/-! ## A392489.P18377711733078405971

`Δ[A124789(A005843(n+4))]`
-/

namespace A392489.P18377711733078405971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124789 (A005843 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A392489.P18377711733078405971

namespace A392489

/-- `Δ[A124789(A005843(n+4))]` -/
def P18377711733078405971.Spec : Prop :=
  ∀ n, P18377711733078405971.a n = A392489 n

end A392489

/-!
# A392490: a(n) = Sum_{k=0..floor(n/3)} binomial(k+1,2*n-6*k+1).

The programs for A392490, the canonical program `A392490.P16833119416044783233` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392490 has offset 0).

The definition of A392490 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/3), C(#+1, 2*n-6*#+1)]` (program `A392490.P16833119416044783233`, by `A392490.P16833119416044783233.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392490.P1985756058173581985

`2*a(n-3)-a(n-6)+a(n-7)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=2, a(4)=0, a(5)=0, a(6)=3`
-/

namespace A392490.P1985756058173581985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 2, 0, 0, 3] fun n a =>
  2 * a (n - 3) - a (n - 6) + a (n - 7)

end

end A392490.P1985756058173581985

namespace A392490

/-- `2*a(n-3)-a(n-6)+a(n-7)` -/
def P1985756058173581985.Spec : Prop :=
  ∀ n, P1985756058173581985.a n = A392490 n

end A392490

/-! ## A392490.P6754639584384008168

`ogf(1/(1-2x^3+x^6-x^7))`
-/

namespace A392490.P6754639584384008168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, -2, 0, 0, 1, -1] n

end

end A392490.P6754639584384008168

namespace A392490

/-- `ogf(1/(1-2x^3+x^6-x^7))` -/
def P6754639584384008168.Spec : Prop :=
  ∀ n, P6754639584384008168.a n = A392490 n

end A392490

/-! ## A392490.P16833119416044783233

`∑{#}[floor(n/3), C(#+1, 2*n-6*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392490

/-- `∑{#}[floor(n/3), C(#+1, 2*n-6*#+1)]` -/
def P16833119416044783233.Spec : Prop :=
  ∀ n, (P16833119416044783233.a n : ℤ) = A392490 n

theorem P16833119416044783233.correct : P16833119416044783233.Spec := by
  intro n
  simp only [A392490]

end A392490

/-! ## A392490.P14654635052065113258

`A017847(2*n+7)`
-/

namespace A392490.P14654635052065113258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017847 (2 * n + 7)

end

end A392490.P14654635052065113258

namespace A392490

/-- `A017847(2*n+7)` -/
def P14654635052065113258.Spec : Prop :=
  ∀ n, P14654635052065113258.a n = A392490 n

end A392490

/-! ## A392490.P9316883915595687738

`A391399(n+4)-Δ[A391399(n)]`
-/

namespace A392490.P9316883915595687738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391399 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391399 (n + 4) - (f1 (n + 1) - f1 n)

end

end A392490.P9316883915595687738

namespace A392490

/-- `A391399(n+4)-Δ[A391399(n)]` -/
def P9316883915595687738.Spec : Prop :=
  ∀ n, P9316883915595687738.a n = A392490 n

end A392490

/-!
# A392491: a(n) = Sum_{k=0..floor(n/4)} binomial(k+1,2*n-8*k+1).

The programs for A392491, the canonical program `A392491.P9841918489896947572` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A392491 has offset 0).

The definition of A392491 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[floor(n/4), C(#+1, 2*n-8*#+1)]` (program `A392491.P9841918489896947572`, by `A392491.P9841918489896947572.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A392491.P12253180548815093300

`2*a(n-4)-a(n-8)+a(n-9)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=2, a(5)=0, a(6)=0, a(7)=0, a(8)=3`
-/

namespace A392491.P12253180548815093300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, 2, 0, 0, 0, 3] fun n a =>
  2 * a (n - 4) - a (n - 8) + a (n - 9)

end

end A392491.P12253180548815093300

namespace A392491

/-- `2*a(n-4)-a(n-8)+a(n-9)` -/
def P12253180548815093300.Spec : Prop :=
  ∀ n, P12253180548815093300.a n = A392491 n

end A392491

/-! ## A392491.P4928177244933706690

`ogf(1/(1-2x^4+x^8-x^9))`
-/

namespace A392491.P4928177244933706690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 0, 0, 0, -2, 0, 0, 0, 1, -1] n

end

end A392491.P4928177244933706690

namespace A392491

/-- `ogf(1/(1-2x^4+x^8-x^9))` -/
def P4928177244933706690.Spec : Prop :=
  ∀ n, P4928177244933706690.a n = A392491 n

end A392491

/-! ## A392491.P9841918489896947572

`∑{#}[floor(n/4), C(#+1, 2*n-8*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A392491

/-- `∑{#}[floor(n/4), C(#+1, 2*n-8*#+1)]` -/
def P9841918489896947572.Spec : Prop :=
  ∀ n, (P9841918489896947572.a n : ℤ) = A392491 n

theorem P9841918489896947572.correct : P9841918489896947572.Spec := by
  intro n
  simp only [A392491]

end A392491

/-! ## A392491.P4540151377997338697

`A017867(2*n+9)`
-/

namespace A392491.P4540151377997338697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017867 (2 * n + 9)

end

end A392491.P4540151377997338697

namespace A392491

/-- `A017867(2*n+9)` -/
def P4540151377997338697.Spec : Prop :=
  ∀ n, P4540151377997338697.a n = A392491 n

end A392491

/-! ## A392491.P1542444577683620124

`A127843(25+2*(n-3))`
-/

namespace A392491.P1542444577683620124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127843 (25 + 2 * ((n : ℤ) - 3)).toNat

end

end A392491.P1542444577683620124

namespace A392491

/-- `A127843(25+2*(n-3))` -/
def P1542444577683620124.Spec : Prop :=
  ∀ n, P1542444577683620124.a n = A392491 n

end A392491

/-!
# A392493: 2-sparse numbers. p-sparse numbers where p is prime are defined in A392498.

The programs for A392493, there is no canonical definition to state claims against.
-/

/-! ## A392493.P11502279528999999269

`record[A378665(2*(n+2))]`
-/

namespace A392493.P11502279528999999269
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378665 (2 * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392493.P11502279528999999269

/-! ## A392493.P1909042759694218150

`eq[3, A384665(n+1)]+1`
-/

namespace A392493.P1909042759694218150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384665 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A392493.P1909042759694218150

/-! ## A392493.P6961697676581372768

`filter[2*(2+n), A294935(#)]`
-/

namespace A392493.P6961697676581372768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294935 (f1 j) = 1) n)

end

end A392493.P6961697676581372768

/-! ## A392493.P5646463927372940108

`∩[2*n, A263837(n+3)]`
-/

namespace A392493.P5646463927372940108
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263837 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392493.P5646463927372940108

/-! ## A392493.P4813614663773757115

`filter[A263837(n+1), A267043(#)]`
-/

namespace A392493.P4813614663773757115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263837 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A267043 (f1 j).toNat = 1) n)

end

end A392493.P4813614663773757115

/-!
# A392494: 3-sparse numbers. p-sparse numbers where p is prime are defined in A392498.

The programs for A392494, there is no canonical definition to state claims against.
-/

/-! ## A392494.P6732048379191338496

`record[A125746(Δ[6*(n+1)²])]`
-/

namespace A392494.P6732048379191338496
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125746 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A392494.P6732048379191338496

/-! ## A392494.P15918308093389935388

`A166720(A151991(n+2))`
-/

namespace A392494.P15918308093389935388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166720 (A151991 (n + 2)).toNat

end

end A392494.P15918308093389935388

/-! ## A392494.P12550608903306731156

`∩[A239310(n+1), A388011(n+1)]`
-/

namespace A392494.P12550608903306731156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239310 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388011 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392494.P12550608903306731156

/-! ## A392494.P16521475291901540659

`filter[A392498(n+3), A079978(#)]`
-/

namespace A392494.P16521475291901540659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392498 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079978 (f1 j).toNat = 1) n)

end

end A392494.P16521475291901540659

/-! ## A392494.P17922370150020473157

`filter[A392498(n+3), A173857(#)]`
-/

namespace A392494.P17922370150020473157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392498 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A173857 (f1 j).toNat = 1) n)

end

end A392494.P17922370150020473157

/-!
# A392495: 3-rigid numbers. p-rigid numbers where p is prime are defined in A392499.

The programs for A392495, there is no canonical definition to state claims against.
-/

/-! ## A392495.P16634705353763736178

`filter[A392499(n+1), A079978(#)]`
-/

namespace A392495.P16634705353763736178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079978 (f1 j).toNat = 1) n)

end

end A392495.P16634705353763736178

/-! ## A392495.P6854971160703909437

`filter[A392499(n+1), A173857(#)]`
-/

namespace A392495.P6854971160703909437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A173857 (f1 j).toNat = 1) n)

end

end A392495.P6854971160703909437

/-! ## A392495.P14326523288433833712

`filter[A392499(n+1), A329680(#)]`
-/

namespace A392495.P14326523288433833712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A329680 (f1 j).toNat = 1) n)

end

end A392495.P14326523288433833712

/-! ## A392495.P4843831438880254945

`∩[A008486(n), A392499(n+1)]`
-/

namespace A392495.P4843831438880254945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392495.P4843831438880254945

/-! ## A392495.P1625080498678999010

`∩[A008585(n), A392499(n+1)]`
-/

namespace A392495.P1625080498678999010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392495.P1625080498678999010

/-!
# A392496: 2-rigid numbers. p-rigid numbers where p is prime are defined in A392499.

The programs for A392496, there is no canonical definition to state claims against.
-/

/-! ## A392496.P12800128601608741827

`filter[A392650(n+1), A294937(#)]`
-/

namespace A392496.P12800128601608741827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392650 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A294937 (f1 j).toNat = 1) n)

end

end A392496.P12800128601608741827

/-! ## A392496.P18424783390683319939

`∪[A002975(n+1), A339343(n+1)]`
-/

namespace A392496.P18424783390683319939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002975 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339343 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392496.P18424783390683319939

/-! ## A392496.P15719805276715295769

`∪[A006037(n+1), A339343(n+1)]`
-/

namespace A392496.P15719805276715295769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006037 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339343 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392496.P15719805276715295769

/-! ## A392496.P17148827483824419818

`∩[2*n, A392499(n+1)]`
-/

namespace A392496.P17148827483824419818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392496.P17148827483824419818

/-! ## A392496.P497612964371397278

`filter[A392499(n+1), A055396(#)]`
-/

namespace A392496.P497612964371397278
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392499 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A055396 (f1 j).toNat = 1) n)

end

end A392496.P497612964371397278

/-!
# A392498: Numbers k > 1 with the smallest prime divisor p, where the sum of divisors d in the range 1 < d < k/p is less than k/p.

The programs for A392498, there is no canonical definition to state claims against.
-/

/-! ## A392498.P18195420369966882104

`∩[A180366(n+1), A401361(n+1)]`
-/

namespace A392498.P18195420369966882104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180366 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401361 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392498.P18195420369966882104

/-! ## A392498.P2117688541028660180

`∩[A180366(n+1), A357875(n+1)]`
-/

namespace A392498.P2117688541028660180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180366 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357875 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A392498.P2117688541028660180

/-!
# A392499: Numbers k > 1 with the smallest prime divisor p, where the sum of divisors d in the range 1 < d < k/p is at least k/p, but no subset of these divisors sums to k/p.

The programs for A392499, there is no canonical definition to state claims against.
-/

/-! ## A392499.P17429757605063310634

`∪[A392495(A016031(2*n+1)), A392496(n+1)]`
-/

namespace A392499.P17429757605063310634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392495 (A016031 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392496 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A392499.P17429757605063310634

